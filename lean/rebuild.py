"""Independent source build. Use 'lake env python3 rebuild.py' after installing mathlib."""
import concurrent.futures as cf, os, subprocess, time, re
from pathlib import Path
root=Path(__file__).resolve().parent
os.chdir(root)
print(subprocess.check_output(['lean','--version'], text=True).strip(), flush=True)
mods={p.stem:p for p in root.glob("*.lean")}
env=dict(os.environ)
env['LEAN_PATH']=str(root)+os.pathsep+env.get('LEAN_PATH','')
for n in mods: (root/(n+'.olean')).unlink(missing_ok=True)
def check(n):
    t=time.time()
    r=subprocess.run(['lean','-j2','-o',n+'.olean','./'+n+'.lean'],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(n, 'OK' if not r.returncode else 'FAILED',round(time.time()-t,2),'s',flush=True)
    if r.stdout: print(r.stdout,flush=True)
    if 'sorryAx' in r.stdout or 'declaration uses ' in r.stdout: raise RuntimeError(n)
    r.check_returncode()
    if n in ['Tower72','Results']:
        allowed={'propext','Classical.choice','Lean.ofReduceBool','Lean.trustCompiler','Quot.sound'}
        reports=dict(re.findall(r"'Tower\.(\w+)' depends on axioms: \[([^\]]*)\]",r.stdout))
        claims = (['lightest','minimum','classification','optimal_design_count','unique_response','decimal_bounds']
                  if n == 'Tower72' else ['seven_iff','second_minimum','second_iff','first_change',
                                         'before_change','after_change','mass_drop','runner_mass_bounds'])
        for name in claims:
            if name not in reports or not set(reports[name].replace(' ','').replace('\n','').split(',')) <= allowed:
                raise RuntimeError('Missing or unexpected axiom report for '+name)
# Parse only module names on single-import lines.
def imports(n):
    return {a.split()[1] for a in mods[n].read_text().splitlines() if a.startswith('import ')} & set(mods)
done=set()
pending=set(mods)
with cf.ThreadPoolExecutor(3) as pool:
    running={}
    while pending or running:
        for n in sorted(pending):
            if imports(n)<=done:
                running[pool.submit(check,n)]=n
                pending.remove(n)
        if not running: raise RuntimeError(pending)
        for f in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
            f.result()
            done.add(running.pop(f))
print(len(done),'modules checked.')
