"""Check the final handoff, expanded archive, four input shapes and pinned build."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def check(ok, what):
    if not ok:
        sys.exit(f"FAILED: {what}")


def manifest(folder):
    lines = (folder / "SHA256SUMS").read_text().splitlines()
    expected = set()
    for line in lines:
        digest, name = line.split("  ", 1)
        path = (folder / name).resolve()
        check(path.is_relative_to(folder) and name not in expected, name)
        check(sha256(path.read_bytes()).hexdigest() == digest, name)
        expected.add(name)
    return expected


outer = manifest(ROOT)
check(len(outer) == 6, "release input count")
inside = manifest(LEAN)
check(len(inside) == 50, "original manifest count")
with ZipFile(ROOT / "archive/Tower-72-Preprint.zip") as z:
    names = set(z.namelist())
    check(len(names) == len(z.infolist()) == 51, "ZIP entry count or duplicates")
    for name in inside | {"SHA256SUMS"}:
        check(z.read("Tower-72-Preprint/" + name) == (LEAN / name).read_bytes(), name)
print("All 50 original checksums pass. All 51 ZIP members match the expanded project.")
with ZipFile(ROOT / "archive/Tower-72-Hexagon.zip") as z:
    tex = (ROOT / "paper/Tower-72-Preprint.tex").read_bytes()
    check(z.namelist() == ["main.tex"] and z.read("main.tex") == tex, "Hexagon TeX")
    check((LEAN / "paper/Tower-72-Preprint.tex").read_bytes() == tex, "paper source")
pdf = "Tower-72-Preprint.pdf"
check((ROOT / "paper" / pdf).read_bytes() == (ROOT / "archive" / pdf).read_bytes(), pdf)
modules = {p.stem for p in LEAN.glob("*.lean")}
roots = json.loads(re.search(r"^roots = (.*)$", (LEAN / "lakefile.toml").read_text(), re.M)[1])
check(len(modules) == len(roots) == 31 and modules == set(roots), "Lean roots")
check((LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.24.0", "Lean")
lock = json.loads((LEAN / "lake-manifest.json").read_text())
revs = {p["name"]: p["rev"] for p in lock["packages"]}
check(revs["mathlib"] == "f897ebcf72cd16f89ab4577d0c826cd14afaafc7", "mathlib commit")
check(all(re.fullmatch("[0-9a-f]{40}", v) for v in revs.values()), "dependency pins")
print("31 Lean roots, pinned dependencies and matching TeX sources.")
for file in [*LEAN.glob("*.lean"), *ROOT.glob("audit/*.lean")]:
    check(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|implemented_by|extern)\b", file.read_text()), file)
for name, n, width in [("cuts", 16, 259), ("extra_cut", 1, 259),
                       ("witnesses", 6, 193), ("extra_vectors", 8, 193)]:
    data = (LEAN / (name + ".txt")).read_bytes()
    rows = data.decode("ascii").splitlines()
    check(len(rows) == n, name)
    for line in rows:
        values = list(map(int, line.split(" ")))
        check(len(values) == width, name)
        check(min(values[:3]) >= 0 if width == 259 else values[0] > 0, name)
    print(sha256(data).hexdigest(), name + ".txt", f"({n} x {width})")
