"""Serial reconstruction of this project's Lean modules from a pinned Mathlib cache."""
import argparse, datetime, hashlib, json, os, pathlib, re, resource, shutil, subprocess, sys, time

BASE = pathlib.Path(__file__).resolve().parent
MODS = ('Defs43 Small43 Cuts43 Counting43 Lower43 Frame43 Nine43 Overlap43 '
        'Isolation43 Contract43 Audit43').split()
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}

def require(b, message):
    if not b:
        raise ValueError(message)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def fingerprint(d):
    return {p.name:digest(p) for p in sorted(d.iterdir()) if p.is_file() and
            (p.suffix == '.lean' or p.name in ('lean-toolchain','lakefile.toml','lake-manifest.json'))}

def inventory(d):
    names = []
    for f in sorted(d.glob('*.lean')):
        ns = None
        for line in f.read_text().splitlines():
            if line.startswith('namespace '):
                ns = line.split()[1]
            if line.startswith('end '):
                ns = None
            tag = re.match(r'^(?:(?:local|noncomputable) )?(theorem|def|abbrev|instance|lemma|structure) ([^ :(]+)',line)
            if tag:
                require(ns is not None,line)
                names.append(ns+'.'+tag[2])
    require(len(names)==len(set(names)), 'duplicate name')
    require('Isolation43.first_orders' in names and 'Isolation43.Literal.pair' in names,
            'missing original statements')
    return names

def verify_report(raw,names):
    types = list(re.finditer(r'^@?(Isolation43\.[^ \t\n]+) : ', raw, re.M))
    require([t[1] for t in types]==names, 'missing, reordered or duplicate types')
    rows={}
    for j,name in enumerate(names):
        block=raw[types[j].start():types[j+1].start() if j+1<len(types) else len(raw)].rstrip()
        m=re.fullmatch(r"(.+?)\n'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", block, re.S)
        require(m is not None and m[1].split(':',1)[1].strip(), 'invalid or absent axiom or type block '+name)
        deps = [t.strip() for t in m[2].split(',')] if m[2] else []
        require(set(deps)<=ALLOW, 'untrusted axioms '+name+str(deps))
        rows[name]={'type':m[1], 'axioms':deps}
    return rows

def test_parser(raw,names):
    broken = [raw.replace('Quot.sound]', '\nsorryAx]', 1),raw.rstrip()[:-1],
              raw.replace('Isolation43.first_orders :', 'Isolation43.fake :',1),
              raw+raw, raw[:raw.index("'Isolation43.Literal.pair'")]]
    for x in broken:
        require(x!=raw,'defective negative sample')
        try:
            verify_report(x,names)
        except ValueError:
            continue
        raise ValueError('audit parser accepted corrupted report')
    require(verify_report(raw.replace('Classical.choice, Quot.sound]', 'Classical.choice,\n  Quot.sound]',1),names)==verify_report(raw,names), 'wrapped list mismatch')
    return len(broken)

def run():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out',required=True,help='New subdirectory under the proof bundle')
    cli.add_argument('--packages',default=os.getenv('CACHE','lean/.lake/packages'))
    a=cli.parse_args()
    out=(BASE/a.out).resolve()
    require(BASE in out.parents and not out.exists(),'output must be a fresh subdirectory')
    src=BASE/'lean'
    cache=pathlib.Path(a.packages).resolve()
    out.mkdir(parents=True,mode=0o700)
    root=out/'src'
    obj=out/'obj'
    root.mkdir()
    obj.mkdir()
    hashes=fingerprint(src)
    require({p.stem for p in src.glob('*.lean')}==set(MODS),'module set')
    for f in hashes:
        require(not (src/f).is_symlink(), 'source symlink')
        shutil.copyfile(src/f,root/f)
    require(hashes==fingerprint(root),'copy changed')
    (out/'source.json').write_text(json.dumps(hashes,indent=2)+'\n')
    names=inventory(root)
    for f in root.glob('*.lean'):
        require(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|opaque)\b|#eval|#reduce|debug\.skipKernelTC', f.read_text()),'forbidden token '+f.name)
    env=os.environ.copy()
    for key in ('LEAN_NUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
        env[key]='1'
    env['TMPDIR']=str(out)
    env.pop('LEAN_SRC_PATH',None)
    env.pop('LEAN_PATH',None)
    meta=json.loads((root/'lake-manifest.json').read_text())
    records=[]
    libs=[str(obj)]
    git={}
    for pkg in meta['packages']:
        path=cache/pkg['name']
        require(pkg['type']=='git','non-git dependency')
        got=subprocess.check_output(['git','--no-optional-locks','-C',str(path),'rev-parse','HEAD'],text=True).strip()
        require(got==pkg['rev'],'dependency revision mismatch '+pkg['name'])
        lib=path/'.lake/build/lib/lean'
        require(lib.is_dir(),'missing cache '+pkg['name'])
        libs.append(str(lib))
        git[pkg['name']]=got
    env['LEAN_PATH']=os.pathsep.join(libs)
    (out/'deps.json').write_text(json.dumps(git,indent=2)+'\n')
    def invoke(command,file):
        before=resource.getrusage(resource.RUSAGE_CHILDREN)
        t=time.monotonic()
        stamp=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
        r=subprocess.run(command,cwd=root,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        after=resource.getrusage(resource.RUSAGE_CHILDREN)
        logs=out/file
        logs.write_text(r.stdout)
        rec=dict(utc=stamp,argv=command,exit=r.returncode,wall_s=round(time.monotonic()-t,4),
            cpu_s=round(after.ru_utime-before.ru_utime+after.ru_stime-before.ru_stime,4),
            cumulative_child_peak_kib=after.ru_maxrss,log=file,sha256=digest(logs))
        records.append(rec)
        with (out/'steps.jsonl').open('a') as log:
            log.write(json.dumps(rec,sort_keys=True)+'\n')
        print(stamp,file,r.returncode,rec['wall_s'],flush=True)
        require(r.returncode==0 and not re.search(r'\berror:|\bwarning:|sorryAx',r.stdout),file+' failed')
        return r.stdout
    version=invoke(['lean','--version'],'version.txt')
    require('version '+(root/'lean-toolchain').read_text().strip().split(':v')[-1]+',' in version,'wrong Lean')
    for mod in MODS:
        raw=invoke(['lean','-j1','-DwarningAsError=true','-o','../obj/'+mod+'.olean',mod+'.lean'],mod+'.log')
        if mod=='Audit43':
            rows=verify_report(raw,names)
            checks=test_parser(raw,names)
            (out/'types.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n')
        else:
            require(raw.strip()=='','unexpected diagnostics '+mod)
    for mod in MODS:
        s=invoke(['leanchecker','--verbose',mod],mod+'.replay')
        require(s.strip()=='replaying '+mod,'wrong replay '+mod)
    require(hashes==fingerprint(root)==fingerprint(src),'input drift')
    summary=dict(modules=len(MODS),replayed=len(MODS),types=len(rows),parser_negative=checks,
        parser_wrapped=True,axioms=sorted({e for r in rows.values() for e in r['axioms']}),
        wall_s=round(sum(r['wall_s'] for r in records),3),cpu_s=round(sum(r['cpu_s'] for r in records),3),
        maxrss_kib=max(r['cumulative_child_peak_kib'] for r in records),audit_sha256=digest(out/'Audit43.log'),
        dependencies='pinned external oleans, repositories checked at HEAD only',status='PASS')
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)
if __name__=='__main__':
    run()
