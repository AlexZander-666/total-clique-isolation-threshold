"""Counter-controls on disposable Lean sources only. No admitted theorem or external writes."""
import os, subprocess, pathlib, argparse, json, hashlib, re
p=pathlib.Path
base=p(__file__).resolve().parent
cli=argparse.ArgumentParser()
cli.add_argument('--build', required=True)
cli.add_argument('--packages',default=os.environ.get('CACHE','lean/.lake/packages'))
cli.add_argument('--out', required=True)
opt=cli.parse_args()
build=(base/opt.build).resolve()
out=(base/opt.out).resolve()
assert base in out.parents and not out.exists() and (build/'summary.json').exists()
out.mkdir(mode=0o700,parents=True)
pkgs=[str((p(opt.packages)/s['name']/'.lake/build/lib/lean').resolve()) for s in
      json.loads((base/'lean/lake-manifest.json').read_text())['packages']]
env=dict(os.environ,LEAN_NUM_THREADS='1',TMPDIR=str(out),LEAN_PATH=os.pathsep.join([str(build/'obj')]+pkgs))
samples=[
  ('offset','Nine43','group w = r + 3 ∨ group w = r + 4','group w = r + 2 ∨ group w = r + 3','decide'),
  ('wrong_order','Contract43','(min (3*k) (2*k+4))','(min (3*k) (2*k+5))','type mismatch'),
  ('drop_own_point','Contract43','v ∈ D ∨ ∃ d ∈ D, G.Adj d v','∃ d ∈ D, G.Adj d v','error'),
  ('edge_threshold','Small43','3 ≤ iota G k ↔ Remote G k','2 ≤ iota G k ↔ Remote G k','type mismatch'),
]
for name,m,good,bad,token in samples:
    source=(base/f'lean/{m}.lean').read_text()
    assert good in source
    for state,t in [('altered',source.replace(good,bad,1)),('restored',source)]:
        path=out/(name+'_'+state+'.lean')
        path.write_text(t)
        got=subprocess.run(['lean','-j1','-DwarningAsError=true',path.name],cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(path.stem+'.log')).write_text(got.stdout)
        print(name,state,hashlib.sha256(t.encode()).hexdigest(),got.returncode,got.stdout.splitlines()[:1],flush=True)
        if state=='restored':
            assert got.returncode==0 and not got.stdout.strip()
        else:
            assert got.returncode!=0 and token in got.stdout.lower() and 'unknown module' not in got.stdout.lower()
print('altered rejected 4/4, original accepted 4/4',flush=True)
