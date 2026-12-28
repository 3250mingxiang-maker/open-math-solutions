#!/usr/bin/env bash
# Build proof modules in dependency order. Only Lean output goes to stdout.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
project="${FORMAL_CONJECTURES:-/tmp/formal-conjectures}"
export LEAN_NUM_THREADS=2 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 NUMEXPR_NUM_THREADS=2
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
work="$here/.work"
build="$work/verified"
mkdir -p "$build"
: >"$build/progress.log"
export LEAN_PATH="$build"
cd "$project"
cmp "$here/original.lean" FormalConjectures/Kourovka/20_12.lean
lake env lean --version | grep -E '^Lean \(version 4\.36\.0,'
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
if [[ ! -f "$work/horn/generated/horn72_seeds.lean" ]]; then
  python -B "$here/horn_replay.py" >"$work/prepare-lean.log" 2>&1 || {
    tail -n 15 "$work/prepare-lean.log" >&2
    exit 1
  }
fi
python -B "$here/horn_replay.py" --check >"$work/checked-input.log"

compile_group() {
  local name="$1" stage source base module
  while read -r stage source; do
    [[ "$stage" == "$name" ]] || continue
    case "$source" in
      generated/*) base="$work/horn/generated"; module="${source#generated/}" ;;
      *) base="$here"; module="$source" ;;
    esac
    [[ "$module" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]]
    printf 'START %s %s\n' "$module" "$(date -u '+%Y-%m-%dT%H:%M:%SZ')" >>"$build/progress.log"
    if ! lake env lean -j2 -R "$base" -o "$build/$module.olean" "$base/$module.lean" \
         >"$build/$module.log" 2>&1; then
      cat "$build/$module.log"
      printf 'FAILED %s\n' "$module" >>"$build/progress.log"
      return 1
    fi
    cat "$build/$module.log"
    printf 'DONE %s %s\n' "$module" "$(date -u '+%Y-%m-%dT%H:%M:%SZ')" >>"$build/progress.log"
  done < "$here/proof-order.txt"
}

compile_group base
# The two branches are independent. The default uses one Lean process at a time.
if [[ "${KOUROVKA_SPLIT:-0}" == 1 ]]; then
  compile_group 71 >"$work/lean-71.log" 2>&1 &
  left=$!
  compile_group 72 >"$work/lean-72.log" 2>&1 &
  right=$!
  rc=0
  wait "$left" || rc=1
  wait "$right" || rc=1
  cat "$work/lean-71.log" "$work/lean-72.log"
  [[ "$rc" == 0 ]] || exit "$rc"
else
  compile_group 71
  compile_group 72
fi
compile_group final
