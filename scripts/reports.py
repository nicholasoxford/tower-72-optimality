"""Check the complete inventory of build successes and axiom reports."""
from pathlib import Path
import re
import sys

lean = Path(__file__).resolve().parents[1] / "lean"
allowed = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}


def reports(text):
    matches = re.findall(r"'((?:Tower|Paper)\.\w+)' depends on axioms: \[([^\]]*)\]", text)
    result = {n: {a.strip() for a in axioms.split(",")} for n, axioms in matches}
    if len(matches) != len(result) or any(not a <= allowed for a in result.values()):
        sys.exit("Unexpected dependency or duplicate axiom report")
    return result


log = Path(sys.argv[1]).read_text()
expected = reports((lean/"logs/lean.txt").read_text())
modules = sorted(p.stem for p in lean.glob("*.lean"))
if sorted(re.findall(r"^(\w+) OK [\d.]+ s$", log, re.M)) != modules or len(modules) != 31:
    sys.exit("Wrong module inventory")
if len(expected) != 26 or reports(log) != expected or "31 modules checked." not in log:
    sys.exit("Axiom report or completion mismatch")
extra = Path(sys.argv[2]).read_text()
if set(reports(extra)) != {"Paper.firstTwo", "Paper.transition", "Paper.loads"}:
    sys.exit("Missing downstream reports")
if re.search(r"sorryAx|declaration uses |error:|FAILED", log + extra):
    sys.exit("Proof failure or placeholder")
print("31 original modules. All 26 original axiom reports match. Three downstream checks passed.")
