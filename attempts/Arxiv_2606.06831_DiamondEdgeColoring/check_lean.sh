#!/usr/bin/env bash
# Run under "lake env" from the pinned, built formal-conjectures project.
# Use --replay to check the main results and their dependencies from an empty environment.
set -euo pipefail
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != --replay ) ]]; then
    echo "usage: $0 [--replay]" >&2
    exit 2
fi
root="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d "$root/.lean-check.XXXXXXXX")"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
export LEAN_NUM_THREADS=2
goal='Arxiv.«2606.06831».d_chromatic_index_le'
listgoal='Arxiv.«2606.06831».d_list_coloring'
sharp='Arxiv.«2606.06831».d_chromatic_index_complete'
lean --version

# Reuse the exact original source for an independent statement in a fresh
# namespace. This check also catches modifications of the upstream snapshot.
python3 -B - "$root" "$build" <<'PY'
import hashlib
import re
import sys
from pathlib import Path

root, build = map(Path, sys.argv[1:])
orig = (root / "original.lean").read_text(encoding="utf-8")
sol = (root / "solution.lean").read_text(encoding="utf-8")
sha = "51fa6610ad9c71a23da52d058fc9a1eda324353a75f6d3f1c27696e749001dd7"
if hashlib.sha256(orig.encode()).hexdigest() != sha:
    sys.exit("Unexpected original.lean (SHA-256, LF line endings)")
ns = "Arxiv.«2606.06831»"
prefix, tail = orig.split("namespace " + ns)
statement, _ = tail.split("  sorry")
expected = statement.replace("category research open", "category research solved")
if not sol.startswith(prefix) or "namespace " + ns + expected not in sol:
    sys.exit("Original imports, definitions or theorem header changed")
for file in ("solution.lean", "list_coloring.lean"):
    text = (root / file).read_text(encoding="utf-8")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide)\b", text):
        sys.exit(f"Unexpected placeholder or unchecked declaration in {file}")
print("PASS original.lean SHA-256, definitions and theorem header")
defs, rest = statement.split("/--\n**Conjecture 1.4**")
header = rest[rest.index("theorem d_chromatic_index_le"):]
reference = ("import solution\n\n/-! Check the original definitions and theorem type. -/\n"
             "namespace DiamondReference\n" + defs +
             "example (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) :\n"
             f"    IsDColoring G c = {ns}.IsDColoring G c := rfl\n\n"
             "example (G : SimpleGraph V) :\n"
             f"    dChromaticIndex G = {ns}.dChromaticIndex G := rfl\n\n" +
             header + f"  exact {ns}.d_chromatic_index_le G\n\n"
             "#print axioms d_chromatic_index_le\nend DiamondReference\n")
(build / "Reference.lean").write_text(reference, encoding="utf-8")
PY

check_axioms() {
    local theorem="$1" logfile="$2"
    grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logfile" ||
        { echo "Unexpected axiom report for $theorem" >&2; exit 1; }
}
lean -j2 -DwarningAsError=true --root="$root" -o "$build/solution.olean" \
    "$root/solution.lean" 2>&1 | tee "$build/solution.log"
check_axioms "$goal" "$build/solution.log"
check_axioms Diamond.Host.Root.lists "$build/solution.log"
check_axioms Diamond.Host.Root.one_omission "$build/solution.log"
check_axioms Diamond.Host.Root.extend "$build/solution.log"
check_axioms Diamond.Host.Core.matching19 "$build/solution.log"
grep -Fxq "'Diamond.degree19' does not depend on any axioms" "$build/solution.log"
lean -j2 -DwarningAsError=true --root="$build" "$build/Reference.lean" \
    2>&1 | tee "$build/reference.log"
check_axioms DiamondReference.d_chromatic_index_le "$build/reference.log"
lean -j2 -DwarningAsError=true --root="$root" -o "$build/list_coloring.olean" \
    "$root/list_coloring.lean" 2>&1 | tee "$build/list_coloring.log"
check_axioms "$listgoal" "$build/list_coloring.log"
check_axioms "$sharp" "$build/list_coloring.log"
check_axioms Diamond.Host.Root.choose_one_less "$build/list_coloring.log"
check_axioms Diamond.Host.Root.choose_lists "$build/list_coloring.log"
check_axioms Diamond.Host.Root.extend_lists "$build/list_coloring.log"
check_axioms Diamond.Groups.choose_lists "$build/list_coloring.log"

python3 -B "$root/verify_uniform.py" --lean-checks "$build/Witness.lean"
lean -j2 -DwarningAsError=true --root="$build" "$build/Witness.lean" \
    2>&1 | tee "$build/witness.log"
for name in comparePath compareCut; do
    grep -Fxq "'DiamondReference.$name' depends on axioms: [propext, Quot.sound]" "$build/witness.log"
done
echo "PASS exact agreement on both matrices and both subdivision trees"
echo "PASS fresh build, original statement and axiom checks"

if [[ $# -eq 1 ]]; then
    leanexport list_coloring -- "$goal" "$listgoal" "$sharp" Diamond.Host.Root.one_omission \
        Diamond.Host.Root.choose_one_less Diamond.Host.Root.extend Diamond.Host.Root.extend_lists \
        Diamond.Host.Core.matching19 Diamond.degree19 > "$build/proof.ndjson"
    # Guard against empty exports, e.g. misspelled target names.
    python3 -B - "$build/proof.ndjson" <<'PY'
import json
import sys

names = {0: ()}
expected = {
    ("Arxiv", "2606.06831", "d_chromatic_index_le"),
    ("Arxiv", "2606.06831", "d_list_coloring"),
    ("Arxiv", "2606.06831", "d_chromatic_index_complete"),
    ("Diamond", "Host", "Root", "one_omission"),
    ("Diamond", "Host", "Root", "choose_one_less"),
    ("Diamond", "Host", "Root", "extend"),
    ("Diamond", "Host", "Root", "extend_lists"),
    ("Diamond", "Host", "Core", "matching19"),
    ("Diamond", "degree19"),
}
with open(sys.argv[1], "rb") as f:
    for line in f:
        if not line.startswith((b'{"in":', b'{"thm":')):
            continue
        row = json.loads(line)
        if "in" in row:
            part = row.get("str", row.get("num"))
            names[row["in"]] = names[part["pre"]] + (part.get("str", part.get("i")),)
        elif "value" in row["thm"]:
            expected.discard(names[row["thm"]["name"]])
if expected:
    sys.exit(f"Missing proofs in the exported environment: {sorted(expected)}")
print("PASS exported target theorems")
PY
    leanchecker --from-export "$build/proof.ndjson"
    leanchecker-paranoid --from-export "$build/proof.ndjson"
    cat > "$build/nanoda.json" <<'JSON'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
    nanoda_bin "$build/nanoda.json" < "$build/proof.ndjson" 2>&1 | tee "$build/nanoda.log"
    grep -Eq '^Checked [1-9][0-9]* declarations with no errors$' "$build/nanoda.log"
fi
