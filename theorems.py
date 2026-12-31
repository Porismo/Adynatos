"""Search trusted Lean propositions locally and certify successful claims in Lean and Nanoda."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import uuid

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'engine'))
import norm_laws
import poly
import reductions
import pure_order
import compose
import registry
from recheck import recheck, source_order
from leanpipe import checked_cmd, tool, tool_env, write_json, publish, replay, require

MODULES = ['AdynatosCatalogue','AdynatosResidues','AdynatosForward','AdynatosRules','Probe']
RESIDUE_MODULES = {'AdynatosResidues','Dilation','Exhaustive','QuadraticDivisor','NormFactor','QuadraticIdentity','LinkedIdentity'}
OPTIONS = 'set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n'
CACHE_VERSION = 'v1'


def _mathlib_fingerprints(env):
    """Identify the compiled Mathlib modules that MODULES import directly."""
    paths = [Path(p) for p in env.get('LEAN_PATH', '').split(os.pathsep) if p and p != '.']
    imports = sorted({
        mod
        for name in ('AdynatosCatalogue', 'AdynatosResidues')
        for mod in re.findall(r'^import\s+(Mathlib\.\S+)', (ROOT/'lean'/(name+'.lean')).read_text(), re.M)
    })
    stamps = []
    for mod in imports:
        rel = Path(*mod.split('.')).with_suffix('.olean')
        found = next((base/rel for base in paths if (base/rel).is_file()), None)
        if found is None:
            return None
        st = found.stat()
        with found.open('rb') as f:
            head = f.read(65536)
            if st.st_size > 65536:
                f.seek(max(0, st.st_size - 65536))
                tail = f.read(65536)
            else:
                tail = b''
        digest = hashlib.sha256(head + tail).hexdigest()
        stamps.append((mod, str(found.resolve()), st.st_size, st.st_mtime_ns, digest))
    return stamps


def _cache_dir():
    raw = os.environ.get('ADYNATOS_CACHE_DIR')
    if raw:
        return Path(raw)
    xdg = os.environ.get('XDG_CACHE_HOME')
    base = Path(xdg) if xdg else Path.home()/'.cache'
    return base/'adynatos'/'oleans'


def _module_cache_key(mods, env, lean):
    """Content-addressed cache key for an ordered tuple of static `lean/*.lean` modules."""
    stamps = _mathlib_fingerprints(env)
    if stamps is None:
        return None
    version = checked_cmd([lean, '--version'], ROOT, env, stdout=subprocess.PIPE).strip()
    h = hashlib.sha256()
    h.update(f'{CACHE_VERSION}\0{version}\0-j2\0-s131072\0'.encode())
    for mod in mods:
        src = (ROOT/'lean'/(mod+'.lean')).read_bytes()
        h.update(mod.encode() + b'\0' + hashlib.sha256(src).digest())
    h.update(json.dumps(stamps, separators=(',', ':')).encode())
    return h.hexdigest()[:32]


def _cache_key(env, lean):
    return _module_cache_key(MODULES, env, lean)


def _local_deps(mod, seen=None):
    """Topological order of static `lean/*.lean` dependencies of `mod`, ending with `mod`."""
    if seen is None:
        seen = set()
    out = []
    path = ROOT/'lean'/(mod+'.lean')
    if mod in seen or not path.is_file():
        return out
    seen.add(mod)
    for line in path.read_text().splitlines():
        m = re.match(r'^\s*import\s+([A-Za-z][A-Za-z0-9_]*)\s*$', line)
        if m and (ROOT/'lean'/(m[1]+'.lean')).is_file():
            out.extend(_local_deps(m[1], seen))
    out.append(mod)
    return out


def prepare_step_module(mod, src, env, lean, compile_one):
    """Copy `lean/<mod>.lean` into `src` and compile or reuse its verified `.olean` cache entry."""
    if (src/(mod+'.olean')).is_file():
        return ''
    shutil.copyfile(ROOT/'lean'/(mod+'.lean'), src/(mod+'.lean'))
    disabled = os.environ.get('ADYNATOS_NO_CACHE', '').lower() in {'1', 'true', 'yes'}
    entry = None
    if not disabled:
        deps = tuple(_local_deps(mod))
        key = _module_cache_key(deps, env, lean)
        if key:
            entry = _cache_dir()/f'mod-{mod}-{key}'
            cached = entry/(mod+'.olean')
            if cached.is_file():
                try:
                    shutil.copyfile(cached, src/(mod+'.olean'))
                    return ''
                except OSError:
                    pass
    log = compile_one(mod)
    if entry is not None and not (entry/(mod+'.olean')).is_file():
        tmp = None
        try:
            entry.parent.mkdir(parents=True, exist_ok=True)
            tmp = entry.parent/f'.tmp-{entry.name}-{os.getpid()}-{uuid.uuid4().hex[:8]}'
            tmp.mkdir()
            shutil.copyfile(src/(mod+'.olean'), tmp/(mod+'.olean'))
            tmp.rename(entry)
        except OSError:
            if tmp is not None:
                shutil.rmtree(tmp, ignore_errors=True)
    return log


def prepare_modules(src, env, lean, compile_one):
    """Copy MODULES into src and compile them, reusing a verified local .olean cache."""
    for mod in MODULES:
        shutil.copyfile(ROOT/'lean'/(mod+'.lean'), src/(mod+'.lean'))
    disabled = os.environ.get('ADYNATOS_NO_CACHE', '').lower() in {'1', 'true', 'yes'}
    entry = None
    if not disabled:
        key = _cache_key(env, lean)
        if key:
            entry = _cache_dir()/key
            if ((entry/'compile.log').is_file()
                    and all((entry/(mod+'.olean')).is_file() for mod in MODULES)):
                try:
                    for mod in MODULES:
                        shutil.copyfile(entry/(mod+'.olean'), src/(mod+'.olean'))
                    return (entry/'compile.log').read_text()
                except OSError:
                    pass
    log = ''
    for mod in MODULES:
        log += compile_one(mod)
    if entry is not None and not entry.exists():
        tmp = None
        try:
            entry.parent.mkdir(parents=True, exist_ok=True)
            tmp = entry.parent/f'.tmp-{entry.name}-{os.getpid()}-{uuid.uuid4().hex[:8]}'
            tmp.mkdir()
            for mod in MODULES:
                shutil.copyfile(src/(mod+'.olean'), tmp/(mod+'.olean'))
            (tmp/'compile.log').write_text(log)
            tmp.rename(entry)
        except OSError:
            if tmp is not None:
                shutil.rmtree(tmp, ignore_errors=True)
    return log


def import_facts(folder, src, compile_one):
    """Replay a trusted structured export, then rebuild its source locally."""
    if folder is None:
        return []
    recheck(folder)
    audit = json.loads((folder/'audit.json').read_text())
    names = audit['roots']
    require(all(re.fullmatch(r'Certified\.result[0-9]+', n) for n in names),
            'expected a structured engine export')
    # The folder's own modules, so an export made with an older module list still loads.
    for mod in source_order(folder):
        require(re.fullmatch('[A-Za-z][A-Za-z0-9_]*',mod), 'invalid module name')
        dest = 'Facts' if mod=='Claims' else mod
        file = src/(dest+'.lean')
        require(not file.exists(), 'conflicting module '+dest)
        shutil.copyfile(folder/(mod+'.lean'),file)
        compile_one(dest)
    return names


def _steps_modules(seeds):
    """Return (modules, used, methods) needed to compile Steps.lean for these seeds."""
    modules = ['Jump']
    # A composed step needs the Lean modules of the step it applies.
    used = [s for seed in seeds for s in compose.leaves(seed)]
    methods = {s.get('method') for s in used}
    methods.update(s['plan']['rule']['kind'] for s in used if s.get('method')=='eliminate')
    if 'exhaustive' in methods:
        methods.add('quotient')
    modules.extend(m for m in ['Dilation','Quotient','Exhaustive'] if m.lower() in methods)
    if methods & {'forced','cube_descent'}:
        modules.append('Forced')
    if 'forced' in methods:
        modules.append('Sweep')
    if 'pure_order' in methods:
        modules.extend(pure_order.MODULES)
    if 'split_norm' in methods:
        modules.extend(['CubeSymbol','SplitNorm'])
    if 'cube_descent' in methods:
        modules.append('CubeDescent')
    if methods & {'square_tail','cubic'}:
        modules.extend(['Reduction','Sieve','Rules'])
    if 'square_tail' in methods:
        modules.extend(['NearSquare','SquareTail'])
    if 'cubic' in methods:
        modules.extend(['Gap','Cubic'])
    if methods & {'power_gap','power_cover'}:
        modules.append('PowerGap')
    if 'power_cover' in methods:
        modules.extend(['FamilyCover','PowerCover'])
    if methods & {'conic','divisor_cover'}:
        methods.update(['norm_factor','quadratic_divisor'])
    if any(s.get('method')=='norm_factor' and ('shifts' in s['plan'] or 'tables' in s['plan'])
           for s in used):
        methods.add('quadratic_divisor')
    if 'quadratic_divisor' in methods:
        modules.append('QuadraticDivisor')
    if methods & {'quadratic_identity','linked_identity'}:
        modules.append('QuadraticIdentity')
    if 'linked_identity' in methods:
        modules.extend(['HilbertSymbol','LinkedIdentity'])
    if 'quadratic_gap' in methods:
        modules.append('QuadraticGap')
    if 'root_obstruction' in methods:
        modules.append('RootObstruction')
    if 'norm_factor' in methods:
        modules.append('NormFactor')
    if 'reductions' in methods:
        modules.extend(reductions.MODULES)
    elif 'product_rules' in methods:
        modules.extend(['Refutation','FiniteRules','ProductRules'])
    if methods & {'integrality','coupled'}:
        modules.append('Integrality')
    if 'coupled' in methods:
        modules.append('Coupled')
    if methods & {'algebraic_cert', 'lrat', 'compose_andor'}:
        modules.append('AlgebraicCert')
    if 'mod_eq' in methods:
        modules.append('AdynatosResidues')
    if 'lrat' in methods:
        modules.append('Lrat')
    if 'descent2' in methods:
        modules.append('Descent2')
    if any(s.get('method') == 'reciprocity' and s.get('plan', {}).get('kind') == 'quartic' for s in used):
        modules.append('QuarticReciprocity')
    if any(s.get('method') == 'reciprocity' and s.get('plan', {}).get('kind') != 'quartic' for s in used):
        modules.extend(['CubeSymbol', 'SplitNorm', 'Reciprocity'])
    modules = list(dict.fromkeys(modules))
    return modules, used, methods


def _record_has_small_witness(rec):
    """True when every binder and hypothesis in `rec` was faithfully parsed (`all_read`)
    and a small integer assignment satisfies all of them — proving the claim is false
    (unprovable in sound Lean), so `#probe` need not search it."""
    if not rec.get('all_read') or rec.get('divides'):
        return False
    try:
        eqs = [poly.from_tree(t) for t in rec.get('polynomials', ())]
        ineqs = []
        for item in rec.get('inequalities', ()):
            p = poly.from_tree(item['poly'])
            if item.get('strict'):
                p = poly.sub(p, poly.const(1))
            ineqs.append(p)
        diseqs = [poly.from_tree(item['poly']) for item in rec.get('disequalities', ())]
        nonzeros = [[poly.from_tree(t) for t in item['polys']] for item in rec.get('nonzeros', ())]
        disjs = [dict(var=int(item['var']), values=[int(v) for v in item['values']])
                 for item in rec.get('disjunctions', ())]
        var_set = {int(v) for v in rec.get('int_vars', ())}
        for p in eqs + ineqs + diseqs:
            var_set.update(poly.variables(p))
        for group in nonzeros:
            for p in group:
                var_set.update(poly.variables(p))
        for dj in disjs:
            var_set.add(dj['var'])
        vars_list = sorted(var_set)
    except (ValueError, KeyError, TypeError):
        return False
    radius = 4 if len(vars_list) <= 2 else 3
    return poly.has_small_witness(
        vars_list, eqs, ineqs, diseqs, disjs, nonzeros=nonzeros, radius=radius
    ) is not None


def propose(cases, src, compile_one, imports, env=None, lean=None, compile_leaf=None, skipped=None):
    """Select a checked intermediate lemma from the elaborated hypotheses."""
    batch = imports+OPTIONS+''.join(
        f'#polynomials "{k}" : ({v})\n' for k,v in cases.items())
    (src/'Equations.lean').write_text(batch)
    run_leaf = compile_leaf or compile_one
    records = [json.loads(s[12:]) for s in run_leaf('Equations').splitlines()
               if s.startswith('POLYNOMIALS ')]
    require([r['id'] for r in records] == list(cases), 'missing polynomial records')
    seeds = {}
    definitions = {}
    traces = {}
    for rec in records:
        method, seed = registry.first(rec, traces, norm_laws.LAWS)
        steps = [(seed, method.module)] if seed else []
        if seed is None:
            # No method has a seed for the equation as written: look for a reduction to one
            # that a typed method takes.
            seed = compose.discover(rec['polynomials'], registry.TYPED)
            if seed:
                inner = seed['plan']['seed']
                steps = [(inner, registry.BY_NAME[inner['method']].module), (seed, compose)]
            else:
                # No chain closes: hand each scaled image to a method with what the scaling
                # says about its solutions.
                seed = compose.pulled(rec['polynomials'], registry.TYPED)
                if seed:
                    steps = [(seed, registry.BY_NAME[seed['method']].module)]
                else:
                    # Try the full-context AND/OR solver (transforms + splits + all leaf engines).
                    seed = compose.discover_context(rec, registry.METHODS)
                    if seed:
                        inner_steps = [
                            (s, registry.BY_NAME[s['method']].module)
                            for s in compose.leaves(seed)
                            if s.get('method') not in ('algebraic_cert', 'lrat') and 'plan' in s
                        ]
                        steps = inner_steps + [(seed, compose)]
                    else:
                        # Nothing closes: the methods that come last, so that they change no
                        # proof the engine has.
                        method, seed = registry.last(rec, traces, norm_laws.LAWS)
                        if seed:
                            steps = [(seed, method.module)]
        for step, module in steps:
            prop, proof = module.emit(step['poly'], step['variables'], step['plan'])
            if prop not in definitions:
                definitions[prop] = (f'AdynatosStep{len(definitions)}', proof)
            step['name'] = definitions[prop][0]
        if seed:
            seeds[rec['id']] = seed
        elif skipped is not None and _record_has_small_witness(rec):
            skipped.add(rec['id'])
    for name in ('reductions', 'dilation', 'exhaustive'):
        if name in traces:
            write_json(src/(name+'.json'), traces[name])
    if seeds:
        modules, used, methods = _steps_modules(seeds.values())
        for mod in modules:
            if env is not None and lean is not None:
                prepare_step_module(mod, src, env, lean, compile_one)
            else:
                shutil.copyfile(ROOT/'lean'/(mod+'.lean'),src/(mod+'.lean'))
                compile_one(mod)
        if 'paired_forms' in methods:
            fields = {s['plan']['module'] for s in used if s.get('method')=='paired_forms'}
            for mod,path in norm_laws.libraries(fields).items():
                dest = src/(mod+'.lean')
                if dest.exists():
                    require(dest.read_bytes()==path.read_bytes(),'conflicting field module '+mod)
                else:
                    shutil.copyfile(path,dest)
                    compile_one(mod)
            modules.extend(sorted(fields))
        source = ''.join(f'import {mod}\n' for mod in modules)+OPTIONS
        degrees = {s['plan']['degree'] for s in used if s.get('method')=='power_transport'}
        for n,module in [(3,'Three'),(4,'Four')]:
            if n in degrees:
                source = f'import Mathlib.NumberTheory.FLT.{module}\n'+source
        for prop,(name,proof) in definitions.items():
            source += f'theorem {name} : {prop} := by\n  '+proof.replace('\n','\n  ')+'\n'
        (src/'Steps.lean').write_text(source)
        compile_one('Steps')
    return seeds


def using(seed, facts):
    prefix = ''.join(f' using {n}' for n in facts)
    if not seed:
        return prefix
    return prefix + f" using {seed['name']} " + ' '.join(map(str,seed['args']))


def math_imports():
    return ''.join(line+'\n' for line in (ROOT/'lean/AdynatosCatalogue.lean').read_text().splitlines()
                   if line.startswith('import Mathlib.'))


def claims_text(rows, tactic=False, facts=()):
    imports = math_imports()
    # Keep the exported terms independent of the tactic and any local .olean files.
    # A direct proof may ignore the proposed intermediate theorem entirely.
    needs_steps = any(r.get('seed') and (tactic or r['seed']['name'] in r.get('term',''))
                      for r in rows.values() if r['status']=='PROVED')
    all_seeds = [r['seed'] for r in rows.values() if r.get('seed')]
    has_residues = needs_steps and bool(set(_steps_modules(all_seeds)[0]) & RESIDUE_MODULES)
    if not tactic and not has_residues and any('Adynatos.Residues.' in row.get('term','') for row in rows.values()):
        checker = (ROOT/'lean/AdynatosResidues.lean').read_text()
        imports = ''.join(line for line in imports.splitlines(True) if line not in checker) + checker
    steps = 'import Steps\n' if needs_steps else ''
    shared = 'import Facts\n' if facts else ''
    source = shared + steps + ('import AdynatosRules\n' if tactic else imports) + OPTIONS + 'set_option linter.unusedVariables false\n'
    for row in rows.values():
        if row['status'] != 'PROVED':
            continue
        proof = f"by adynatos {row['depth']}{using(row.get('seed'),facts)}" if tactic else row['term'].replace('\n','\n  ')
        name = row['theorem']
        source += f"\ntheorem {name} : {row['statement']} :=\n  {proof}\n#print axioms {name}\n"
    return source


def targets_text(targets):
    return math_imports() + OPTIONS + ''.join(f'def {k} : Prop := {v}\n' for k,v in targets.items())


def search(cases, depth, out, facts_dir=None, *, targets=None, declarations=None, replay_tactic=False):
    require(type(depth) is int and depth >= 1, 'positive round limit required')
    require(isinstance(cases,dict) and cases and all(
        re.fullmatch('[a-zA-Z][a-zA-Z0-9_]*',k) and isinstance(v,str) and v.strip()
        for k,v in cases.items()), 'expected {identifier: trusted Lean proposition}')
    require(not out.exists() or not any(out.iterdir()), 'choose a fresh output directory')
    out.parent.mkdir(parents=True,exist_ok=True)
    env = tool_env()
    lean = tool('lean', env)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        src = Path(tmp)
        def compile_one(mod):
            return checked_cmd([lean,'-j2','-s131072','-o',mod+'.olean',mod+'.lean'],
                               src,env,stdout=subprocess.PIPE)
        def compile_leaf(mod):
            return checked_cmd([lean,'-j2','-s131072',mod+'.lean'],
                               src,env,stdout=subprocess.PIPE)
        log = prepare_modules(src, env, lean, compile_one)
        facts = import_facts(facts_dir,src,compile_one)
        imports = 'import Probe\n' + ('import Facts\n' if facts else '')
        skipped = set()
        seeds = propose(cases,src,compile_one,imports,env=env,lean=lean,compile_leaf=compile_leaf,skipped=skipped)
        if seeds:
            imports += 'import Steps\n'
        pending = [k for k in cases if k not in skipped]
        by_id = {}
        if pending:
            queries = imports+OPTIONS+''.join(
                f'#probe "{k}" {depth}{using(seeds.get(k),facts)} : ({cases[k]})\n' for k in pending)
            (src/'Requests.lean').write_text(queries)
            if skipped:
                print('Searching',len(pending),'claims',f'({len(skipped)} skipped via witness)',flush=True)
            else:
                print('Searching',len(pending),'claims',flush=True)
            log += compile_leaf('Requests')
            records = [json.loads(line[9:]) for line in log.splitlines() if line.startswith('ADYNATOS ')]
            require([r['id'] for r in records] == pending, 'missing or unexpected search record')
            by_id = {r['id']: r for r in records}
        (src/'search.log').write_text(log)
        rows, names = {}, []
        for key in cases:
            row = dict(statement=cases[key],status='UNKNOWN')
            if key in seeds:
                row['seed'] = seeds[key]
            record = by_id.get(key)
            if record and record['depth']:
                rec_copy = dict(record)
                rec_copy.pop('id', None)
                name = 'AdynatosClaim_'+key
                names.append(name)
                row.update(status='PROVED',theorem=name,**rec_copy)
            rows[key] = row
        audit = dict(roots=[],lean='NO_CLAIMS',nanoda='NO_CLAIMS')
        if names:
            header = ''
            if targets:
                (src/'Targets.lean').write_text(targets_text(targets))
                compile_one('Targets')
                header = 'import Targets\n'
            claims = src/'Claims.lean'
            # Replaying generated branches directly avoids costly elaboration of
            # pretty-printed reflected certificates. Both routes use the same checkers.
            tactic = replay_tactic
            precompiled = None
            if not tactic:
                claims.write_text(header + claims_text(rows,facts=facts))
                test = subprocess.run([lean,'-j2','-s131072','-o','Claims.olean','Claims.lean'],
                                      cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                if test.returncode:
                    (src/'term_rendering.log').write_bytes(test.stdout)
                    tactic = True
                else:
                    precompiled = test.stdout.decode(errors='replace')
            if tactic:
                claims.write_text(header + claims_text(rows,True,facts))
            audit = replay(src,[],names,True,libraries=[],prefix=targets or (),
                           precompiled_claims=precompiled)
            audit['proof_format'] = 'lean_tactic' if tactic else 'lean_terms'
        audit.update(round_limit=depth,facts=facts,results=rows,proved=len(names),unknown=len(cases)-len(names))
        write_json(src/'audit.json',audit)
        write_json(src/'inputs.json',cases)
        if declarations is not None:
            write_json(src/'manifests.json', declarations)
        publish(src,out)
        return audit


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cases', type=Path, default=ROOT/'theorem_cases.json',
                   help='trusted local Lean source in a JSON object')
    p.add_argument('--facts',type=Path,help='trusted local proof directory from engine/prove.py --lean --nanoda')
    p.add_argument('--depth',type=int,default=3)
    p.add_argument('--out',type=Path,default=Path('theorem_run'))
    a = p.parse_args()
    report = search(json.loads(a.cases.read_text()),a.depth,a.out.resolve(),a.facts)
    print(report['proved'],'PROVED,',report['unknown'],'UNKNOWN.')
