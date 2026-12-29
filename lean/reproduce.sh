#!/bin/sh
# Supplemental checks, independent of the Lean build.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
testdir="$(mktemp -d)"
trap 'rm -rf "$testdir"' EXIT
python3 create_cuts.py "$testdir/cuts.txt" "$testdir/extra_cut.txt"
cmp "$testdir/cuts.txt" cuts.txt
cmp "$testdir/extra_cut.txt" extra_cut.txt
echo 'All 17 cut rows reproduced byte for byte.'
python3 create_vectors.py "$testdir/witnesses.txt" "$testdir/extra_vectors.txt" > "$testdir/exact-peaks.json"
cmp "$testdir/witnesses.txt" witnesses.txt
cmp "$testdir/extra_vectors.txt" extra_vectors.txt
echo 'All 14 exact displacement vectors reproduced byte for byte.'
python3 rawcheck.py cuts.txt
