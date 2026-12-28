# Olson constants for finite abelian groups

Start with [the proof and its scope](solution.md). The claims concern
the strict square inequality for a zero-sum-free set and comparison
with the cyclic group of the same order. The auxiliary chapters cover
[direct search](finite.md), [projection](projection.md),
[involutions](involutions.md), [large sets](effective.md),
[fixed-order descent](descent.md), [the initial choices](cubes.md)
and [the Lean argument](formal.md). The [short quotient test](quotient_exact.md)
is an additional check of 38 direct cases.

## What is certified

The proof combines mathematics and deterministic computation. The
CPU reproduction uses the C++ and Python files and data included here.
A complete reproduction of the exhaustive exclusions requires executing
the searches. Trial totals and the supplied transcript are useful for
comparison only. In particular the named declarations
`conditional_erdos_olson_threshold` and `conditional_subocz_conjecture`
in [FiniteInputs.lean](FiniteInputs.lean) have hypotheses covering
80–323 and 324–4,557. A successful build of all 530 modules checks
those implications together with the other formal results.
It does not remove the finite hypotheses.

## CPU reproduction

Use a writable copy of this directory on a 64-bit host. The audit used
Python 3.12 on Windows and Python 3 on Linux, with a C++20 compiler for
the Linux CPU engines. Use Python 3.11 or newer with its standard library
and GCC with C++20 support. Set `CXX` to the compiler executable if it
is not `g++`. Run from this directory in a Linux shell. Keep assertions
enabled in Python and C++. Do not pass `-O` to Python or define `NDEBUG`.

```sh
export OMP_NUM_THREADS=2 MKL_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 NUMEXPR_NUM_THREADS=2
export LEAN_NUM_THREADS=2 LAKE_JOBS=2
python3 -B inventory.py
python3 -B orbit_tables.py
python3 -B replay.py --only-search --workers 1
python3 -B verify_quotients.py
```

The four commands check the order joins, reconstruct the Lean search
tables, run short positive and negative search controls, and repeat
the 38 supplementary quotient decisions with their literal controls.
For all required CPU checks, run the following separately.

```sh
python3 -B replay.py --full --workers 1
```

The full command includes the short search tests, the arithmetic and
certificate verifiers, both initial-selection enumerations, construction
of the descent data and all direct searches. It can take many CPU hours.
Use `--portable` for scalar shifts. The optional `--strict-counts`
also requires identical trial counts. Equal-key sorting may differ
between standard libraries. The results for each group must always
agree. The standalone `python3 -B audit_small.py --maxima` extends
the independent triple enumeration through 192. The extra quotient
test is independent of the full command.

For an arithmetic-only review use `python3 -B audit_threshold.py`,
`python3 -B audit_projection.py` and `python3 -B constants.py`.
The fixed-order command `python3 -B audit_descent.py` also runs a
finite initial-selection search. `python3 -B audit_cubes.py` implements
the second enumeration. See [the reproduction details](solution.md)
for test sizes and optional controls.

## Lean 4.36.0

Use a separate checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
with built dependencies. The Round 2 checkout was at
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`, with mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Lean at
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Set
`FORMAL_CONJECTURES` to its absolute root, the directory containing
`FormalConjectures/` and the Lake configuration. The exact reference
statement is included as [text](specification/OlsonConstants.lean.txt).
Its LF-normalized SHA-256 is
`0ef38625ec8948acb46e6c7441fb13844b3ed69d0206944ef8bb317c9811078f`.
Its two open declarations are outside the proof inventory.

```sh
export FORMAL_CONJECTURES=/absolute/path/to/formal-conjectures
python3 -B verify_lean.py --audit-log
python3 -B verify_lean.py
```

The first command validates the supplied transcript without compiling.
The second builds from empty temporary storage with one
`lake env lean -j2` process per module in dependency order and replaces
`lean.log` only on success. All 2,274 theorem and lemma reports must
have dependencies contained in `propext`, `Classical.choice` and
`Quot.sound`. The proof modules retain their submitted LF-normalized
contents. From PowerShell set the checkout with
`$env:FORMAL_CONJECTURES = 'C:\path\to\formal-conjectures'` and use
`python -B` in place of `python3 -B`.

The distribution manifest refers to the delivered bytes. Check it with
`sha256sum -c MANIFEST.sha256` before any command that replaces
the transcript. Temporary build directories and the external Lean
toolchain are outside the manifest.
