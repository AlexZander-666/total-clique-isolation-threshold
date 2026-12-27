#!/bin/bash
# Usage from a fresh copy: bash scripts/replay.sh /path/to/packages recheck
set -euo pipefail
umask 077
cd "$(dirname "$0")"/..
export LC_ALL=C.UTF-8 LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 NUMEXPR_NUM_THREADS=1
test "$#" = 2
packages=$(realpath -e "$1")
out="$2"
[[ "$out" =~ ^[a-zA-Z][a-zA-Z0-9_-]*$ ]]
[[ ! -e "$out" && ! -L "$out" ]]
sha256sum --check --quiet SHA256SUMS
mkdir "$out"
export TMPDIR="$PWD/$out"
python3 -IB controls.py > "$out/first.log"
python3 -Bs sharp_controls.py > "$out/sharp.log"
python3 -Bs fixed_check.py > "$out/fixed.log"
for log in first.log sharp.log fixed.log; do
  cmp "expected/$log" "$out/$log"
  tail -n 1 "$out/$log"
done
python3 -IB verify.py --packages "$packages" --out "$out/build" | tee "$out/build.log"
for log in source.json deps.json types.json Audit43.log; do
  cmp "expected/$log" "$out/build/$log"
done
python3 -IB countercheck.py --packages "$packages" --build "$out/build" --out "$out/negative" | tee "$out/negative.log"
cmp expected/negative.log "$out/negative.log"
sha256sum --check --quiet SHA256SUMS
printf '%s\n' 'PASS | source manifest, three graph checks, construction, replay, types, axioms, controls'
