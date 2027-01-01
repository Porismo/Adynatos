"""Replay a saved kernel export with Nanoda, without invoking Lean or the search.

With --rebuild, Lean also recompiles the saved sources. They must produce the
saved export byte for byte, and each recorded statement must follow from its
root theorem. Use --rebuild only on trusted proof directories, because Lean
executes any metaprograms in the saved sources.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import AXIOMS,compile_module,tool,tool_env,require,printed_root


def _sha256_file(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def _stream_gzip_to_proc(gz_path, argv, env):
    """Stream a gzipped NDJSON export directly into `nanoda_bin` stdin (O(64 KiB) RAM)."""
    proc = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    out_buf, err_buf = [], []
    def _drain(s, b):
        b.append(s.read()); s.close()
    t1 = threading.Thread(target=_drain, args=(proc.stdout, out_buf))
    t2 = threading.Thread(target=_drain, args=(proc.stderr, err_buf))
    t1.start(); t2.start()
    broken = False
    with gzip.open(gz_path, 'rb') as gz:
        while True:
            chunk = gz.read(65536)
            if not chunk:
                break
            if not broken:
                try:
                    proc.stdin.write(chunk)
                except BrokenPipeError:
                    broken = True
    if not broken:
        try:
            proc.stdin.close()
        except BrokenPipeError:
            pass
    rc = proc.wait()
    t1.join(); t2.join()
    if rc != 0:
        raise subprocess.CalledProcessError(rc, argv, output=out_buf[0] if out_buf else b'', stderr=err_buf[0] if err_buf else b'')
    return (out_buf[0] if out_buf else b'').decode()


def _streams_equal(stream_a, stream_b):
    """Verify exact byte-for-byte equality of two binary streams in O(64 KiB) RAM."""
    buf_a = b''
    buf_b = b''
    eof_a = False
    eof_b = False
    while True:
        if not buf_a and not eof_a:
            buf_a = stream_a.read(65536)
            if not buf_a:
                eof_a = True
        if not buf_b and not eof_b:
            buf_b = stream_b.read(65536)
            if not buf_b:
                eof_b = True
        if eof_a and eof_b:
            return not buf_a and not buf_b
        if (eof_a and not buf_a) or (eof_b and not buf_b):
            return False
        n = min(len(buf_a), len(buf_b))
        if buf_a[:n] != buf_b[:n]:
            return False
        buf_a = buf_a[n:]
        buf_b = buf_b[n:]


def recheck(folder, *, quiet=False, rebuild=False):
    folder=folder.resolve()
    manifest={}
    for line in (folder/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        require(Path(name).name==name and name not in manifest,'invalid manifest')
        manifest[name]=digest
        require(_sha256_file(folder/name)==digest,'changed file '+name)
    require({'audit.json','proof.ndjson.gz','Claims.lean','nanoda.log'}<=manifest.keys(),'missing files')
    audit=json.loads((folder/'audit.json').read_text())
    roots=audit['roots']
    require(roots and len(roots)==len(set(roots)) and audit['nanoda']=='PASS' and audit['lean']=='PASS',
            'no double-checked roots')
    results=audit['results']
    require(isinstance(results,dict) and all(
        r.get('status') in {'IMPOSSIBLE','PROVED','UNKNOWN'}
        and (r['status']!='UNKNOWN' or 'theorem' not in r)
        for r in results.values()), 'invalid result status')
    require([r['theorem'] for r in results.values() if r['status'] in {'IMPOSSIBLE','PROVED'}]==roots,
            'missing or duplicated root')
    cases=json.loads((folder/'inputs.json').read_text()) if 'inputs.json' in manifest else None
    is_claim_batch=('round_limit' in audit or (
        isinstance(cases,dict) and bool(cases) and all(type(v) is str for v in cases.values())))
    if is_claim_batch:
        # Theorem search saves the claims it was given. The audit must report them unchanged.
        require('inputs.json' in manifest and isinstance(cases,dict),'missing files')
        require(cases.keys()==results.keys()
                and all(cases[key]==r['statement'] for key,r in results.items()),
                'inputs.json and audit.json state different claims')
    cfg=dict(use_stdin=True,num_threads=2,stack_size_bytes=67108864,
             nat_extension=True,string_extension=True,permitted_axioms=AXIOMS,
             unpermitted_axiom_hard_error=True,print_success_message=True,
             pp_declars=roots,pp_to_stdout=True)
    env=tool_env()
    checker=tool('nanoda_bin',env)
    with tempfile.TemporaryDirectory() as tmp:
        config=Path(tmp)/'config.json'
        config.write_text(json.dumps(cfg))
        msg=_stream_gzip_to_proc(folder/'proof.ndjson.gz',[checker,str(config)],env)
    require(f"Checked {audit['declarations']} declarations with no errors" in msg,'declaration count')
    for root in roots:
        require(printed_root(msg,root),'missing proof '+root)
    if rebuild:
        bind(folder,audit,folder/'proof.ndjson.gz',env)
    if not quiet:
        print(msg)
        if rebuild:
            print(f'The sources rebuild the saved export. All {len(roots)} recorded statements follow from their roots.')
    return folder/'proof.ndjson.gz'


def source_order(folder):
    """The saved Lean modules that Claims needs, each after the modules it imports."""
    names=[line.split('  ',1)[1] for line in (folder/'SHA256SUMS').read_text().splitlines()]
    sources={name[:-5] for name in names if name.endswith('.lean')}
    order=[]
    def visit(module):
        if module not in order:
            for dep in re.findall(r'^import\s+(\S+)',(folder/(module+'.lean')).read_text(),re.M):
                if dep in sources:
                    visit(dep)
            order.append(module)
    visit('Claims')
    return order


def bind(folder,audit,saved_gz,env):
    """Rebuild the export from the saved sources and prove each recorded statement from its root."""
    order=source_order(folder)
    # Searches given target statements export their definitions before the roots.
    prefix=re.findall(r'^def (\S+) : Prop :=',(folder/'Targets.lean').read_text(),re.M) if 'Targets' in order else []
    claims=(folder/'Claims.lean').read_text()
    header=[l for l in claims.splitlines() if l.startswith(('open ','set_option ')) and not l.endswith(' in')]
    bound=['import Claims',*header]
    for i,r in enumerate(r for r in audit['results'].values() if r['status'] in {'IMPOSSIBLE','PROVED'}):
        statement=r['statement'].replace('\n','\n    ')
        bound.append(f"theorem AdynatosBound{i} : ({statement}) := @{r['theorem']}")
    lean=tool('lean',env)
    with tempfile.TemporaryDirectory() as tmp:
        for module in order:
            shutil.copyfile(folder/(module+'.lean'),Path(tmp)/(module+'.lean'))
            compile_module(tmp,module,env,lean)
        proc=subprocess.Popen([tool('leanexport',env),'Claims','--',*prefix,*audit['roots']],cwd=tmp,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        err_buf=[]
        t_err=threading.Thread(target=lambda: (err_buf.append(proc.stderr.read()),proc.stderr.close()))
        t_err.start()
        if isinstance(saved_gz,(bytes,bytearray)):
            import io
            same=_streams_equal(proc.stdout,io.BytesIO(saved_gz))
        else:
            with gzip.open(saved_gz,'rb') as gz:
                same=_streams_equal(proc.stdout,gz)
        # Drain any remaining stdout if mismatch stopped early so leanexport exits cleanly.
        while proc.stdout.read(65536):
            pass
        proc.stdout.close()
        rc=proc.wait()
        t_err.join()
        stderr_txt=(err_buf[0] if err_buf else b'').decode(errors='replace')
        require(rc==0,'leanexport failed\n'+stderr_txt[-3500:])
        require(same,'the saved export is not the one its sources produce')
        (Path(tmp)/'Bound.lean').write_text('\n'.join(bound)+'\n')
        compile_module(tmp,'Bound',env,lean)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path,help='a saved proof folder, with its SHA256SUMS')
    parser.add_argument('--rebuild',action='store_true',
                        help='also recompile the saved sources with Lean and bind the export and statements to them')
    args=parser.parse_args()
    recheck(args.folder,rebuild=args.rebuild)
