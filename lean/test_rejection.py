"""Run after rebuild.py under the same Lean environment. Only temporary copies change."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os, shutil, subprocess
root = Path(__file__).resolve().parent

def lean(work, module, should_pass):
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(work),str(root),env.get("LEAN_PATH","")])
    p = subprocess.run(["lean","-j2","-o",module+".olean","./"+module+".lean"], cwd=work,
                       env=env, text=True, capture_output=True)
    output = p.stdout+p.stderr
    if should_pass:
        if p.returncode: raise RuntimeError(output)
    elif not (p.returncode and "native_decide" in output and "false" in output):
        raise RuntimeError("Expected the certificate check to evaluate to false.\n"+output)
    print(module, "passed" if should_pass else "correctly rejected the altered data", flush=True)

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    for module in ("Data","Validate","Primal"):
        shutil.copy(root/(module+".lean"),work)
    for name, field in [("cuts.txt",3),("witnesses.txt",1)]:
        lines=(root/name).read_text().splitlines()
        fields=lines[0].split()
        fields[field]=str(int(fields[field])+1)
        lines[0]=" ".join(fields)
        (work/name).write_text("\n".join(lines)+"\n")
    lean(work,"Data",True)
    lean(work,"Validate",False)
    lean(work,"Primal",False)
