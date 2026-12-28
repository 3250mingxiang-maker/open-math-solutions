#!/usr/bin/env bash
# Reproduce only the finished cases. The two partial lists have deliberate gaps.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 NUMEXPR_NUM_THREADS=2
project="${FORMAL_CONJECTURES:-/tmp/formal-conjectures}"
bin="$(cd "$project" && lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
[[ "$(cadical --version)" == '2.1.2' ]]
mkdir -p .work
g++ -std=c++17 -O3 -fPIC -shared consequences.cpp -o consequences.so
g++ -std=c++17 -O3 -fPIC -shared short_joins.cpp -o short_joins.so
{ python -B active_triangles.py;
  python -B triangle_audit.py; } | cmp - triangles.log
python -B active_tables.py --check
python -B mark_audit.py | cmp - mark-audit.log
python -B -u trace_triples.py 3 6 3
cmp .work/check-363-0/results.log trace-363.log
python -B audit_triples.py 3 6 3 trace-363.log | cmp - audit-363.log
python -B -u table_trace.py 3 5 4 --start 0 --stop 8
python -B -u table_trace.py 3 5 4 --start 149 --stop 262
cat .work/tables-354-{0,149}/results.log | cmp - trace-354-partial.log
python -B -u table_trace.py --joins 4 4 4 --start 6 --stop 9
python -B -u table_trace.py --joins 4 4 4 --start 9 --stop 11
python -B -u table_trace.py 4 4 4 --start 16 --stop 29
python -B -u table_trace.py 4 4 4 --start 127 --stop 730
cat .work/tables-444-{6-joins,9-joins,16,127}/results.log | cmp - trace-444-partial.log
for i in 0 5; do
  python -B -u table_trace.py --joins --wide 4 4 4 --start "$i" --stop "$((i+1))"
done
cat .work/tables-444w-{0,5}-joins/results.log | cmp - trace-444w.log
python -B audit_tables.py | cmp - tables-audit.log
echo "PASS recorded slices only"
