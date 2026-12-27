# Reproduction and formal scope

The [proof](solution.md) uses finite computations together with the classification and the structural arguments in the linked chapters. All witness files, the two group-theory source distributions and the auxiliary Lean files are included. The software environment is external. The audit used Python 3.12.10, NumPy 2.4.6, SymPy 1.14.0 and a prepared Formal Conjectures checkout with Lean 4.36.0. Use the indicated Python version for the seed decoders and leave assertions enabled.

## Replay

From this directory, give [the runner](verify.py) the checkout path and a log directory outside the proof tree.

~~~powershell
python -B verify.py E:\AI\open-math-hunter\datasets\formal-conjectures ..\logs
~~~

The default runs both stages. Use `--stage core` or `--stage sources` to run them separately. Each stage works in a fresh temporary copy. The runner limits the two parallel witness decoders and the independent binary replay to two workers, passes `-j2` to Lean and restricts numerical library threading. It records input hashes, commands, exit codes, timings and log hashes in `core_inputs.json`, `core_runs.json`, `sources_inputs.json` and `sources_runs.json`. The source manifest covers the entire distribution. The core manifest covers its executable inputs and certificates. The temporary copy is discarded after comparison.

| Calculation | Executable inputs |
|---|---|
| Permutation witnesses and exhaustive subset | `explore.py verify grid.jsonl`, `audit.py`, `enumerate_small.py` |
| Binary word certificates | `large_search.py verify large.jsonl --jobs 2`, `orthogonal_search.py verify orthogonal.jsonl --jobs 2`, `binary_audit.py`, `binary_full.py` |
| Binary dimension 14 and general matrix witnesses | `rank7_binary.py verify`, `matrix_cert.py verify` |
| Uniform tails and smaller fields | `coverage.py`, `low_rank.py` |
| Character product samples | `class_products.py` |
| Exceptional groups | `g2_check.py`, `triality.py`, `ree4.py`, `f4_check.py`, `e_roots.py`, `e_check.py` |
| Degree tables and independent arithmetic | `small_degrees.py`, `independent_audit.py`, `independent3.py`, `small_counts.py` |
| Lean integration | `combine.py` and the eight source files below |
| Maximal classes, orders and fusion records | `verify_bhrd_atlas.py` |

The core stage regenerates and compares `CheckAll.lean` and `counts.jsonl`. The [independent arithmetic implementation](independent_audit.py) checks endpoints, root and torus calculations, the field ranges and their complement, the 436 matrix pairs and the long polynomial test for the binary certificates. The [full binary replay](binary_full.py) uses the seed decoders to obtain the input matrices and independently checks the required word properties. See [the mathematical inference](large_search.md) and the [additional independent checks](independent3.py). The stored data are inputs. Each computation establishes the finite conditions specified in the corresponding proof.

## Source authentication

The [source verifier](verify_bhrd_atlas.py) can also be run directly with the Python standard library. No GAP installation or network access is required.

~~~powershell
python -B verify_bhrd_atlas.py
~~~

The default inputs are [ClassicalMaximals 1.4](sources/ClassicalMaximals-1.4.zip) and [CTblLib 1.3.11](sources/ctbllib-1.3.11.tar.gz). Pass `--classical PATH` for a matching unpacked source tree or the supplied ZIP layout, and `--ctbllib PATH` for the original tar archive. The program requires the pinned source hashes. The ZIP contains the complete [v1.4 tree](https://github.com/gap-packages/ClassicalMaximals/tree/v1.4) with paths relative to the root of the package. The [CTblLib distribution](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbllib-1.3.11.tar.gz) is unmodified. Each archive contains its own license and attribution.

For the classical groups the verifier translates the relevant GAP dispatch and size assignments to a computation on constructor names, parameters and orders. It compares the multiset with a separate inventory and checks the order allowances. See [the inventory and field reductions](classical_rows.md). The computation does not construct subgroup matrices or prove completeness of a classification. For the [Tits group](ree4.md) it reads the actual maximal list, follows table aliases, checks fusion records, and compares orders and multiplicities with the numerical calculation. It also checks the [small exceptional groups of type G₂](G2.md). Fields used to test uniform estimates in higher dimensions provide regression tests. The uniform deductions are in [the class count](class_count.md) and [the dimension bounds](rank_bounds.md).

## Lean

The reference statement is `FormalConjectures/Kourovka/21_25.lean`. The eight files formalize auxiliary results only. The universal theorem remains a handwritten proof with finite computations. The runner uses `lake env lean -j2` in the checkout, requires every printed axiom list to equal `[propext, Classical.choice, Quot.sound]`, compares the printed names with the source directives and writes `axioms.json`.

* [Partial.lean](Partial.lean), [Products.lean](Products.lean) and [Transport.lean](Transport.lean) give 15 declarations. [CheckAll.lean](CheckAll.lean) integrates the same 15 under the reference import.
* [Round2.lean](Round2.lean) checks nine declarations in `SylowUniform`, including retention of Sylows, normalizer and product bounds, three-frame and exponent inequalities, and conjugacy of joins from one double coset.
* [AuditCore.lean](AuditCore.lean) checks enlargement and a conditional torus avoidance criterion.
* [Audit3.lean](Audit3.lean) checks the symplectic allowance, the counterexample to the smaller cubic order bound, and the comparison at \(G_2(5)\).
* [RankOne.lean](RankOne.lean) repeats the two enlargement and avoidance results and adds three results on the totient and the nonsplit criterion. In total the eight files print 49 axiom lists for 32 distinct declaration names.

In particular, `SylowUniform.generate_of_orders` proves the following statement. For any finite group let \(\mathcal U\) be a finite set of actual subgroups such that every proper subgroup lies in some member. If
\[
 |N_G(P)|\,|N_G(R)| \sum_{M\in\mathcal U}|M|^2
   < |G|^2 |P|\,|R|,
\]
then there are Sylows for the two primes whose join is top. Taking all conjugates of representatives multiplies each summand by at most the corresponding index. This yields the reciprocal-index criterion used in the handwritten \(E_8\) argument.
