#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
(
  cd lean
  timeout 1800 lake build Incidences
  lake env lean -DwarningAsError=true Incidences.lean | diff -u ../verification/axioms.txt -
)
for name in matrix trees patterns planes; do
  python3 -B "verification/$name.py" | diff -u "verification/$name.json" -
done
printf '%s\n' 'Verified: 11 Lean sources, 57 axiom reports, four exact suites.'
