"""Kernel-checked export. A Python verdict alone is never sufficient."""
from pathlib import Path
import gzip
import json
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import io
from contextlib import redirect_stdout
import threading
import uuid
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from gaps import blocks
from prove import run
from check import verify

ROOT=Path(__file__).resolve().parents[1]
AXIOMS=['propext','Classical.choice','Quot.sound']
LIB=['Reduction','Sieve','Zero','Orbit','Chunks','SquareCube','Rules','Gap','Spread','FactorRule','Balance','Allocation']
CACHE_VERSION='v2'
_VERSION_CACHE={}
_MATHLIB_STAMP_CACHE={}


def _sha256_file(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def cached_tool_version(argv,env):
    key=(tuple(argv),env.get('PATH',''))
    hit=_VERSION_CACHE.get(key)
    if hit is None:
        hit=checked_cmd(list(argv),ROOT,env,stdout=subprocess.PIPE).strip()
        _VERSION_CACHE[key]=hit
    return hit


def cache_disabled():
    return (os.environ.get('ADYNATOS_NO_CACHE','').lower() in {'1','true','yes'}
            or os.environ.get('NO_CACHE','').lower() in {'1','true','yes'})


def cache_dir():
    raw=os.environ.get('ADYNATOS_CACHE_DIR')
    if raw:
        return Path(raw)
    xdg=os.environ.get('XDG_CACHE_HOME')
    base=Path(xdg) if xdg else Path.home()/'.cache'
    return base/'adynatos'/'oleans'


def _mathlib_stamp(mod,paths):
    for base in paths:
        found=base/Path(*mod.split('.')).with_suffix('.olean')
        if found.is_file():
            resolved=str(found.resolve())
            st=found.stat()
            ckey=(resolved,st.st_size,st.st_mtime_ns)
            digest=_MATHLIB_STAMP_CACHE.get(ckey)
            if digest is None:
                with found.open('rb') as f:
                    head=f.read(65536)
                    if st.st_size>65536:
                        f.seek(max(0,st.st_size-65536))
                        tail=f.read(65536)
                    else:
                        tail=b''
                digest=hashlib.sha256(head+tail).hexdigest()
                _MATHLIB_STAMP_CACHE[ckey]=digest
            return (mod,resolved,st.st_size,st.st_mtime_ns,digest)
    return None


def local_deps(mod,seen=None,sources=None):
    """Topological order of static local `.lean` dependencies of `mod`, ending with `mod`."""
    if seen is None:
        seen=set()
    out=[]
    path=(sources.get(mod) if sources is not None else None) or (ROOT/'lean'/(mod+'.lean'))
    if mod in seen or not Path(path).is_file():
        return out
    seen.add(mod)
    for line in Path(path).read_text().splitlines():
        m=re.match(r'^\s*import\s+([A-Za-z][A-Za-z0-9_]*)\s*$',line)
        if m:
            dep=m[1]
            dep_path=(sources.get(dep) if sources is not None else None) or (ROOT/'lean'/(dep+'.lean'))
            if Path(dep_path).is_file():
                out.extend(local_deps(dep,seen,sources))
    out.append(mod)
    return out


def mathlib_fingerprints(env,mods,sources=None):
    """Identify every Mathlib `.olean` imported across `mods` (complete transitive binding)."""
    paths=[Path(p) for p in env.get('LEAN_PATH','').split(os.pathsep) if p and p!='.']
    imports=set()
    for name in mods:
        p=(sources.get(name) if sources is not None else None) or (ROOT/'lean'/(name+'.lean'))
        if Path(p).is_file():
            imports.update(re.findall(r'^import\s+(Mathlib\.\S+)',Path(p).read_text(),re.M))
    stamps=[]
    for mod in sorted(imports):
        st=_mathlib_stamp(mod,paths)
        if st is None:
            return None
        stamps.append(st)
    return stamps


def module_cache_key(mods,env,lean,sources=None):
    """Content-addressed cache key binding Lean version, local source bytes, and all imported Mathlib `.olean`s."""
    stamps=mathlib_fingerprints(env,mods,sources)
    if stamps is None:
        return None
    version=cached_tool_version([lean,'--version'],env)
    h=hashlib.sha256()
    h.update(f'{CACHE_VERSION}\0{version}\0-j2\0-s131072\0'.encode())
    for mod in mods:
        p=(sources.get(mod) if sources is not None else None) or (ROOT/'lean'/(mod+'.lean'))
        src_bytes=Path(p).read_bytes()
        h.update(mod.encode()+b'\0'+hashlib.sha256(src_bytes).digest())
    h.update(json.dumps(stamps,separators=(',',':')).encode())
    return h.hexdigest()[:32]


def prepare_cached_module(mod,src,env,lean,compile_one,*,source_path=None,sources=None):
    """Copy `<mod>.lean` into `src` and compile or reuse its verified `.olean` cache entry."""
    src=Path(src)
    path=Path(source_path) if source_path is not None else (
        Path(sources[mod]) if sources is not None and mod in sources else ROOT/'lean'/(mod+'.lean'))
    dest_lean=src/(mod+'.lean')
    if not dest_lean.exists():
        shutil.copyfile(path,dest_lean)
    if (src/(mod+'.olean')).is_file():
        return ''
    entry=None
    if not cache_disabled():
        deps=tuple(local_deps(mod,sources=sources))
        key=module_cache_key(deps,env,lean,sources=sources)
        if key:
            entry=cache_dir()/f'mod-{mod}-{key}'
            cached=entry/(mod+'.olean')
            if cached.is_file():
                try:
                    shutil.copyfile(cached,src/(mod+'.olean'))
                    return ''
                except OSError:
                    pass
    log=compile_one(mod)
    if entry is not None and not (entry/(mod+'.olean')).is_file():
        tmp=None
        try:
            entry.parent.mkdir(parents=True,exist_ok=True)
            tmp=entry.parent/f'.tmp-{entry.name}-{os.getpid()}-{uuid.uuid4().hex[:8]}'
            tmp.mkdir()
            shutil.copyfile(src/(mod+'.olean'),tmp/(mod+'.olean'))
            tmp.rename(entry)
        except OSError:
            if tmp is not None:
                shutil.rmtree(tmp,ignore_errors=True)
    return log


def _json_safe(x):
    if isinstance(x, dict):
        return {
            (k if isinstance(k, (str, int, float, bool)) or k is None else str(k)): _json_safe(v)
            for k, v in x.items()
        }
    if isinstance(x, (list, tuple)):
        return [_json_safe(v) for v in x]
    return x


def write_json(path,x):
    path.write_text(json.dumps(_json_safe(x),indent=2,ensure_ascii=False)+'\n')


def require(ok,why):
    if not ok:
        raise RuntimeError(why)


def checked_cmd(argv,cwd,env,**options):
    r=subprocess.run(argv,cwd=cwd,env=env,stderr=subprocess.PIPE,**options)
    msg=(r.stderr or b'').decode(errors='replace')
    s=(r.stdout or b'').decode(errors='replace')
    require(r.returncode==0,f'{argv[0]} failed ({r.returncode})\n'+(s+msg)[-3500:])
    return s+msg


def tool_env():
    env=os.environ.copy()
    # Optional machine-local pointers. The portable distribution needs only
    # a Lean/mathlib environment, e.g. via lake env.
    hints=ROOT/'local.json'
    if hints.exists():
        p=json.loads(hints.read_text())
        env['PATH']=p['bin']+os.pathsep+env.get('PATH','')
        env['LEAN_PATH']=p['LEAN_PATH']
    paths=env.get('LEAN_PATH','').split(os.pathsep)
    env['LEAN_PATH']=os.pathsep.join(['.']+[str(Path(p).resolve()) for p in paths if p and p!='.'])
    return env


def tool(name,env):
    # Prefer the binaries in the active toolchain to a global installation.
    path=shutil.which(name,path=env.get('PATH'))
    require(path is not None, f'Missing {name}. Activate the requested Lean toolchain.')
    return path


def printed_root(output,name):
    # Nanoda can render a theorem's fully quantified type or display binders first.
    return re.search(r'^theorem '+re.escape(name)+r'(?=\s*[:({\[])',output,re.M) is not None


def _strip_comments_and_strings(source):
    """Replace Lean line comments, nested block comments and string literals with spaces."""
    out,i,n,depth=[],0,len(source),0
    while i<n:
        if depth:
            if source.startswith('/-',i):
                depth+=1; i+=2
            elif source.startswith('-/',i):
                depth-=1; i+=2
            else:
                if source[i]=='\n':
                    out.append('\n')
                i+=1
            continue
        if source.startswith('--',i):
            j=source.find('\n',i)
            if j<0:
                break
            out.append('\n'); i=j+1
        elif source.startswith('/-',i):
            depth=1; out.append(' '); i+=2
        elif source[i]=='"':
            out.append(' '); i+=1
            while i<n and source[i]!='"':
                if source[i]=='\\' and i+1<n:
                    i+=2
                else:
                    if source[i]=='\n':
                        out.append('\n')
                    i+=1
            if i<n:
                i+=1
        else:
            out.append(source[i]); i+=1
    return ''.join(out)


def untrusted(source,log):
    """Return the first sign of sorry, custom axiom, unsafe, or native evaluation, or None."""
    # Lean warns about sorry (in backticks now, in single quotes before); also statically
    # inspect comment/string-stripped Lean source for sorry, axiom, unsafe, implemented_by,
    # and native evaluation so offline soundness checks cannot miss them.
    found=re.search(r"declaration uses [`']sorry[`']|\bsorryAx\b",log)
    if found is None:
        code=_strip_comments_and_strings(source)
        found=re.search(
            r'\bsorry\b|\bsorryAx\b'
            r'|^\s*(?:(?:private|protected|noncomputable)\s+)*axiom\b'
            r'|\bunsafe\b|\bimplemented_by\b'
            r'|\bnative_decide\b|\bdecide\s+(?:\+[A-Za-z0-9_]+\s+)*\+native\b'
            r'|\bLean\.ofReduce(?:Bool|Nat)\b|\bLean\.trustCompiler\b',
            code,
            re.M,
        )
    return found and found[0]


def compile_module(src,module,env,lean):
    """Compile one module as the pipeline does and refuse sorry or native evaluation."""
    args=[lean,'-j','2','-s','131072','-o',module+'.olean',module+'.lean']
    msg=checked_cmd(args,src,env,stdout=subprocess.PIPE)
    found=untrusted((Path(src)/(module+'.lean')).read_text(),msg)
    require(found is None,f'untrusted Lean dependency in {module}: {found}')
    return msg


def replay(src,modules,names,nanoda=True,threads=2,libraries=LIB,*,prefix=(),precompiled_claims=None,cached_libraries=False):
    """Compile from text and export optional target definitions before the proof roots."""
    env=tool_env()
    lean=tool('lean',env)
    if nanoda:
        exporter=tool('leanexport',env)
        checker=tool('nanoda_bin',env)
    version=cached_tool_version([lean,'--version'],env)
    out=[version]
    def compile_one(module):
        msg=compile_module(src,module,env,lean)
        print('Lean checked',module,flush=True)
        return module+'\n'+msg
    lib_sources={m: Path(src)/(m+'.lean') for m in libraries}
    for m in libraries:
        if cached_libraries:
            msg=prepare_cached_module(m,src,env,lean,compile_one,source_path=lib_sources[m],sources=lib_sources)
            out.append(msg if msg else m+'\n')
        else:
            out.append(compile_one(m))
    with ThreadPoolExecutor(max_workers=threads) as pool:
        out.extend(pool.map(compile_one,modules))
    if precompiled_claims is not None:
        found=untrusted((Path(src)/'Claims.lean').read_text(),precompiled_claims)
        require(found is None,f'untrusted Lean dependency in Claims: {found}')
        print('Lean checked Claims',flush=True)
        roots='Claims\n'+precompiled_claims
    else:
        roots=compile_one('Claims')
    out.append(roots)
    for name in names:
        match=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",roots)
        if match:
            require(set(match[1].split(', '))<=set(AXIOMS),'unexpected axiom in '+name)
        else:
            require("'"+name+"' does not depend on any axioms" in roots,'missing Lean audit for '+name)
    (src/'lean.log').write_text('\n'.join(out))
    info=dict(toolchain=version,allowed_axioms=AXIOMS,roots=names,lean='PASS',nanoda='NOT_REQUESTED')
    if nanoda:
        cfg=dict(use_stdin=True,num_threads=2,stack_size_bytes=67108864,
            nat_extension=True,string_extension=True,permitted_axioms=AXIOMS,
            unpermitted_axiom_hard_error=True,print_success_message=True,
            pp_declars=names,pp_to_stdout=True)
        write_json(src/'nanoda.json',cfg)
        print('Nanoda checking exported declarations',flush=True)
        # Stream leanexport stdout directly into nanoda_bin stdin and proof.ndjson.gz
        # in 64 KiB chunks (zero uncompressed proof.ndjson disk writes or extra passes).
        exp_proc=subprocess.Popen(
            [exporter,'Claims','--',*prefix,*names],
            cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
        )
        chk_proc=subprocess.Popen(
            [checker,'nanoda.json'],
            cwd=src,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
        )
        chk_out,chk_err,exp_err=[],[],[]
        def _drain(stream,bucket):
            bucket.append(stream.read())
            stream.close()
        t1=threading.Thread(target=_drain,args=(chk_proc.stdout,chk_out))
        t2=threading.Thread(target=_drain,args=(chk_proc.stderr,chk_err))
        t3=threading.Thread(target=_drain,args=(exp_proc.stderr,exp_err))
        t1.start(); t2.start(); t3.start()
        first_buf=bytearray()
        meta_parsed=False
        chk_broken=False
        with gzip.open(src/'proof.ndjson.gz','wb',compresslevel=6) as z:
            while True:
                chunk=exp_proc.stdout.read(65536)
                if not chunk:
                    break
                if not meta_parsed:
                    nl=chunk.find(b'\n')
                    if nl>=0:
                        first_buf.extend(chunk[:nl])
                        info['export']=json.loads(first_buf)['meta']
                        meta_parsed=True
                    else:
                        first_buf.extend(chunk)
                z.write(chunk)
                if not chk_broken:
                    try:
                        chk_proc.stdin.write(chunk)
                    except BrokenPipeError:
                        chk_broken=True
        exp_proc.stdout.close()
        if not chk_broken:
            try:
                chk_proc.stdin.close()
            except BrokenPipeError:
                pass
        exp_rc=exp_proc.wait()
        chk_rc=chk_proc.wait()
        t1.join(); t2.join(); t3.join()
        exp_msg=(exp_err[0] if exp_err else b'').decode(errors='replace')
        require(exp_rc==0,f'{exporter} failed ({exp_rc})\n'+exp_msg[-3500:])
        require(meta_parsed,'empty leanexport output')
        result=(chk_out[0] if chk_out else b'').decode(errors='replace')+(chk_err[0] if chk_err else b'').decode(errors='replace')
        require(chk_rc==0,f'{checker} failed ({chk_rc})\n'+result[-3500:])
        m=re.search(r'Checked (\d+) declarations with no errors',result)
        require(m and int(m[1])>=len(names),'no Nanoda completion')
        for name in names:
            require(printed_root(result,name),'missing Nanoda root '+name)
        (src/'nanoda.log').write_text(result)
        info.update(nanoda='PASS',declarations=int(m[1]),
                    nanoda_version=cached_tool_version([checker,'--help'],env).splitlines()[0])
    return info


def ints(xs):
    if not all(type(v) is int for v in xs):
        raise ValueError('only integer coefficients are supported')
    return '['+', '.join(str(v) for v in xs)+']'


class Emitter:
    def __init__(self,src):
        self.src=src
        self.ids=count()
        self.modules=[]
        self.details=[]

    def emit(self,p,t):
        """Return a Lean proposition and proof term for a fully covered input."""
        rule=t['rule']
        if rule=='cover':
            parts=[self.emit(x,y) for x,y in zip(p['cases'],t['children'],strict=True)]
            prop,term='True','True.intro'
            for q,e in reversed(parts):
                prop=f'({q}) ∧ ({prop})'
                term=f'(And.intro ({e}) ({term}))'
            return prop,term
        if rule=='invariant':
            labels=sorted(p['states'])
            ids={k:i for i,k in enumerate(labels)}
            seq=lambda row:ints([ids[i] for i in row])
            edges='['+', '.join(f'({ids[x]}, {ids[y]})' for x,y in p['edges'])+']'
            self.details.append({'labels':labels})
            return (f"Separated {seq(p['start'])} {seq(p['goal'])} {edges}",
                    f"separation (closed:={seq(t['closed'])}) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        if rule=='balance':
            l,n=ints(p['offset']),ints(p['product'])
            m=t['modulus']
            self.details.append(dict(rule=rule,modulus=m))
            return (f'ExcludedBalance {l} {n}',
                f'balanceRule (m:={m}) (L:={l}) (N:={n}) (by decide) (by decide +kernel)')
        if rule=='assignment':
            l,r,m,h=p['offset'],p['divisor'],p['quotient'],t['limit']
            ints([l,r,m,h])
            self.details.append(dict(rule=rule,limit=h))
            return (f'¬ Assigned {l} {r} {m}',
                f'noAssignment_sound (L:={l}) (R:={r}) (M:={m}) (H:={h}) (by decide +kernel)')
        if rule=='spread':
            from factors import emit
            tag='ProductCase'+str(next(self.ids))
            prop,text=emit(p,t,tag)
            self.modules.append(tag)
            self.details.append(dict(module=tag,**t))
            (self.src/(tag+'.lean')).write_text(text)
            return prop,tag+'.excluded'
        if rule=='ray':
            from rays import emit
            tag='SquareRay'+str(next(self.ids))
            text=emit(p['B'],p['min'],t,tag)
            self.modules.append(tag)
            self.details.append(dict(module=tag,**t))
            (self.src/(tag+'.lean')).write_text(text)
            return f"PolyExcluded [1] {ints(p['B'])} {p['min']}",tag+'.excluded'
        if rule=='divisors':
            lo=p['min']
            ints([lo])
            if abs(p['B'][0])>100000:
                raise ValueError('polynomial replay budget exceeded')
            return (f"PolyExcluded {ints(p['A'])} {ints(p['B'])} {lo}",
                    'poly_sound (by decide +kernel) (by decide +kernel)')
        if p['kind']=='power':
            a,b,c,n=(p[key] for key in ('a','b','c','n'))
            ints([a,b,c,n])
            prop=f'∀ x y : ℤ, {a}*y^2+({b}) ≠ {c}*x^{n}'
            if rule=='residue':
                m=t['modulus']
                ints([m])
                return prop,f'direct_sound (a:={a}) (b:=({b})) (c:={c}) (n:={n}) (m:={m}) (by decide) (by decide +kernel)'
            if rule=='norm' and (c,n)==(4,3):
                tag='ReductionCase'+str(next(self.ids))
                text,info=blocks(a,b,tag)
                self.modules.append(tag)
                self.details.append(dict(module=tag,**info))
                (self.src/(tag+'.lean')).write_text(text)
                return prop,tag+'.excluded'
        raise ValueError('no Lean translation for this proof rule')


def export(problems,output,nanoda=False,application=None):
    """Only supported and fully verified denials are released as IMPOSSIBLE."""
    output=Path(output).resolve()
    require(not output.exists() or (output.is_dir() and not any(output.iterdir())),
            'Choose an empty directory for fresh evidence: '+str(output))
    output.parent.mkdir(exist_ok=True,parents=True)
    evidence={key:run(p) for key,p in problems.items()}
    with redirect_stdout(io.StringIO()):
        verify(problems,evidence)
    print("Preliminary certificate checks complete",flush=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        src=Path(tmp)
        emitter=Emitter(src)
        for lib in LIB:
            shutil.copyfile(ROOT/'lean'/(lib+'.lean'),src/(lib+'.lean'))
        rows={}
        names=[]
        claims=[]
        imports=['SquareCube','Rules','Balance','Allocation']
        if application is not None:
            imports+=application.setup(src)
        for i,(key,p) in enumerate(problems.items()):
            if evidence[key]['status']!='IMPOSSIBLE':
                rows[key]=dict(status='UNKNOWN',reason='open branch')
                continue
            start=len(emitter.modules)
            pos=len(emitter.details)
            try:
                prop,proof=emitter.emit(p,evidence[key]['tree'])
            except ValueError as exc:
                rows[key]=dict(status='UNKNOWN',reason=str(exc))
                for mod in emitter.modules[start:]:
                    (src/(mod+'.lean')).unlink()
                del emitter.modules[start:]
                del emitter.details[pos:]
                continue
            name='Certified.result'+str(i)
            if application is not None:
                name,prop,proof=application.bind(key,p,prop,proof)
            names.append(name)
            claims.append(f'theorem {name} : {prop} := by\n  exact {proof}\n#print axioms {name}\n')
            rows[key]=dict(status='IMPOSSIBLE',theorem=name,statement=prop,parts=emitter.details[pos:])
        if names:
            source=''.join('import '+x+'\n' for x in imports+emitter.modules)
            source+='\nopen Adynatos\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
            (src/'Claims.lean').write_text(source+'\n'.join(claims))
            audit=replay(src,emitter.modules,names,nanoda,cached_libraries=True)
        else:
            audit=dict(lean='NO_PROOFS',nanoda='NO_PROOFS',roots=[])
        # Verification errors above abort this transaction without releasing results.
        audit['results']=rows
        audit['modules']=emitter.modules
        write_json(src/'inputs.json',problems)
        write_json(src/'audit.json',audit)
        publish(src,output)
    for key,row in rows.items():
        print(key,row['status'],row.get('theorem',row.get('reason','')))
    return rows

def publish(src,output):
    for f in list(src.iterdir()):
        if f.suffix not in {'.lean','.json','.gz','.log'}:
            f.unlink()
    (src/'SHA256SUMS').write_text(''.join(
        _sha256_file(f)+'  '+f.name+'\n'
        for f in sorted(src.iterdir()) if f.is_file()))
    if output.exists():
        output.rmdir()
    src.rename(output)


def certify(inputs,output,libraries,claims,obligations,nanoda=True):
    """Prove necessary conditions without upgrading an open parent to an exclusion."""
    output=Path(output).resolve()
    require(not output.exists() or (output.is_dir() and not any(output.iterdir())),
            'Choose an empty directory for fresh evidence: '+str(output))
    output.parent.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        src=Path(tmp)
        for mod,path in libraries.items():
            shutil.copyfile(path,src/(mod+'.lean'))
        rows={}
        names=[]
        modules=[]
        for i,(tag,(root,statement,proof)) in enumerate(claims.items()):
            require(root not in names,'duplicate theorem')
            names.append(root)
            mod='Case'+str(i)
            modules.append(mod)
            source=''.join('import '+m+'\n' for m in libraries)
            source+='set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
            source+=f'theorem {root} : {statement} := by\n  {proof}\n'
            (src/(mod+'.lean')).write_text(source)
            rows[tag]=dict(status='PROVED',theorem=root,statement=statement)
        source=''.join('import '+m+'\n' for m in [*libraries,*modules])
        source+=''.join('#print axioms '+n+'\n' for n in names)
        (src/'Claims.lean').write_text(source)
        audit=replay(src,modules,names,nanoda,libraries=list(libraries),cached_libraries=True)
        audit.update(results=rows,modules=modules)
        write_json(src/'audit.json',audit)
        write_json(src/'inputs.json',inputs)
        write_json(src/'obligations.json',obligations)
        publish(src,output)
    return audit
