#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .verify/paper
cp paper/Tower-72-Preprint.tex .verify/paper/main.tex
cd .verify/paper
for pass in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex > "pass-$pass.log"
done
if grep -Ei 'undefined references|undefined citations|undefined on input|missing character|overfull' main.log; then
  exit 1
fi
grep -F 'Output written on main.pdf (8 pages' main.log
