#!/usr/bin/env bash
# Run after check-lean.sh has built the earlier 347 modules in .work/verified.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
project="${FORMAL_CONJECTURES:-/tmp/formal-conjectures}"
build="$here/.work/verified"
generated="$here/.work/horn/generated"
test -f "$build/Reduction.olean"
export LEAN_PATH="$build" LEAN_NUM_THREADS=1 PYTHONHASHSEED=0
cd "$project"
python -B "$here/horn_replay.py" --check >"$build/continuation-input.log"
for mod in horn72_p21 horn72_p22 horn72_p23 horn72_p24 suffix72 finish_435 three_rows cycle_rows scaled_grid scaled_lift; do
  base="$here"
  if [[ "$mod" == horn72_p* ]]; then base="$generated"; fi
  lake env lean -j1 -R "$base" -o "$build/$mod.olean" "$base/$mod.lean" | tee "$build/$mod.log"
done
