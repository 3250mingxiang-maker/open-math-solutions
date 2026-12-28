#!/usr/bin/env bash
# From scratch, using the Lean 4.36.0 project's dependencies and its CaDiCaL.
# --short uses no historical logs or native library. See solution.md.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != "--short") ]]; then
  echo "usage: $0 [--short]" >&2
  exit 2
fi
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 NUMEXPR_NUM_THREADS=2
export LEAN_NUM_THREADS=2 KOUROVKA_NATIVE=0 PYTHONDONTWRITEBYTECODE=1
export PYTHONHASHSEED=0
project="${FORMAL_CONJECTURES:-/tmp/formal-conjectures}"
bin="$(cd "$project" && lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
[[ "$(cadical --version)" = '2.1.2' ]]
python -c 'import pysat; print("python-sat",pysat.__version__)'
python -B square_certificate.py | tee square-certificate.log
python -B parallel_certificate.py | tee parallel-certificate.log
python -B parallel_audit.py | tee parallel-audit.log
python -B overlap_certificate.py | tee overlap-certificate.log
python -B overlap_audit.py | tee overlap-audit.log
python -B triangle_certificate.py | tee triangle-certificate.log
python -B triangle_audit.py | tee triangle-audit.log
python -B block_certificate.py | tee block-certificate.log
python -B block_audit.py | tee block-audit.log
python -B -u horn_replay.py | tee horn-replay.log
python -B -u horn_audit.py | tee horn-audit.log
./check-lean.sh 2>&1 | tee lean.log
if [[ ${1:-} == "--short" ]]; then
  for k in 71 72 85; do
    python -B -u verify_contacts.py "$k" | tee "contact-$k.log"
    python -B -u outside435.py "$k" | tee "outside-$k.log"
  done
  python -B audit_round3.py --short | tee short-audit.log
  exit 0
fi
g++ -std=c++17 -fPIC -shared -O3 consequences.cpp -o consequences.so
python -B audit_round2.py
python -B audit_trees.py
python -B audit_435.py --deep
python -B check_cosets.py
python -B verify_cycle.py
python -B coset85.py | tee coset85.log
python -B -u actions435.py | tee actions435.log
for k in 71 72 85; do
  python -B -u verify_contacts.py "$k" | tee "contact-$k.log"
  python -B -u outside435.py "$k" | tee "outside-$k.log"
done
for part in a b 71; do
  python -B -u trace_prior.py "$part" | tee "trace-$part.log"
done
python -B -u prior_audit.py | tee prior-clauses.log
python -B audit_round3.py --repeated .work/prior | tee round3-audit.log
