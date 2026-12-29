#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$PWD/.verify
mkdir -p "$out"
python3 scripts/integrity.py
python3 scripts/physical.py | tee "$out/physical.log"
cd lean
sh reproduce.sh | tee "$out/python.log"
diff -u logs/python.txt "$out/python.log"
# Restore only pinned dependencies. No project olean is reused by rebuild.py.
lake exe cache get Mathlib.Data.Real.Sqrt Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination \
  Mathlib.Algebra.BigOperators.Ring.Finset
lake env python3 rebuild.py | tee "$out/lean.log"
lake env bash -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean -j2 ../audit/Statements.lean' | tee "$out/statements.log"
python3 ../scripts/reports.py "$out/lean.log" "$out/statements.log"
lake env python3 test_rejection.py | tee "$out/rejection.log"
diff -u logs/rejection.txt "$out/rejection.log"
python3 ../scripts/integrity.py
