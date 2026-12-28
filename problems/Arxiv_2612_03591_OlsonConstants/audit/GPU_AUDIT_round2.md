# Independent direct search in Round 2

The two implementations used for direct bounds have different traversal
orders. [The CPU package](patched/README.md) works without a GPU. This
additional audit uses [a new kernel](gpu_rows.cu), [a Python driver](gpu_audit.py)
and [a job selector](gpu_jobs.py). The selector takes only the list of
groups, their proposed targets, and scheduling information from earlier
records. It recomputes the target for each group. A historical search
count never discharges a case.

## Why this search suffices

Let $S(A)$ be the support of subset sums including the empty sum, and
$U(A)$ its points with exactly one representation by a subset of
positions. Flipping signs on $D$ translates both sets by $-\sum D$,
via symmetric difference on the indexing subsets. Thus a choice of signs
makes the terms zero-sum-free exactly when $U(A)$ is nonempty. In this
case every subfamily also admits such signs. In a free set no zero or
opposite pair is possible, so one label per nonzero class modulo sign
suffices, including each nonzero involution once. Orienting distinct
classes cannot introduce repetitions.

For the required excluded size $k$, use $f(0)=0$, $f(k)=|G|$, and for
$0<j<k$ use $\lfloor j^2/2\rfloor+1$ except at 4 and 7 where the
added unit is omitted. These are **tests**, never assumed theorems.
The search reports a failure for any visited family with nonempty $U$
and $|S|\le f(j)$. A desired counterexample would yield such a failure
at or before $k$. Take the least cardinality $j$ of a failure. The
cases $0,1,2$ are impossible since the supports have sizes $1,2,4$.
For an $r$-subfamily $B$ of a least failure, split a unique representation
between $B$ and its complement. Its sum has a unique decomposition as
a sum of their support points. The unique-expression form of the
Scherk sumset bound gives
\[
 |S(B)|+|S(A\setminus B)|-1\le |S(A)|,\qquad
 |S(B)|\le f(j)-f(j-r).
\]
This includes $r=j$ because the support of the empty family is a
singleton. See the proof in [finite.md](patched/finite.md). Consequently
we can discard a child of size $r$ and support $s$ if $s$ exceeds the
maximum of $f(j)-f(j-r)$ over $r\le j\le k$. Otherwise it needs at
least the **minimum** of $j-r$ over all admissible $j$. No monotonicity
of the differences is used. Take the maximum with the parent's
requirement minus one. A retained, nonfailing node has a positive
requirement, so the unsigned decrement is valid. An insufficient pool
of eligible children cannot complete a least failure.

## Symmetries and traversal

Coordinates use the largest cyclic factor fastest. Nonzero sign classes
are sorted by decreasing element order with a fixed integer tie break.
The CPU constructs coordinate multiplications by units and shears in
which the source order times the increment is zero in the destination.
It checks every permutation is bijective, fixes zero and respects adding
every generating basis element at every argument. This proves additivity
on the product. Closure under these permutations on unordered pairs,
including the diagonal, is computed by a queue, scanning starting
pairs in increasing order. A subgroup of all automorphisms suffices.

Take the lexicographically first sorted image of a least failure under
this subgroup. Its first label is a singleton orbit minimum. Its first
pair is a pair orbit minimum. In fact **every** pair in it has orbit
minimum at least this first pair. Otherwise some image of the entire
family starts at or below the offending smaller pair. The pair roots
and the pair compatibility masks therefore retain this image. The
diagonal is used only to test the first label, never as a pair of terms.

At each node test *all* available one-term extensions. Order the live
ones by increasing new support size and then by label. For each child
keep only its earlier live siblings compatible with it and with every
previous choice. If a least failure remains, its last live extension in
this ordering leaves all its other terms available. All needed prefix
bounds hold by the inequality above. Induction reaches the failure.
Checking the new support against its own boundary precedes any
insufficient-population return. The partial popcount can stop once
every active lane has exceeded its upper limit, since the limit includes
the boundary itself.

## State, device and controls

With $T=x+S$ and $V=x+U$ the exact updates are
\[
 S'=S\cup T,\qquad U'=(U\setminus T)\cup(V\setminus S).
\]
The first part of $U'$ alone tests nonemptiness. Taking complements of
subsets of the enlarged family interchanges unique representations
using $x$ and omitting $x$. The saved child uses both parts.

* For cyclic row length $q$ the row occupies $\lceil q/32\rceil$ words.
  There are at most 31 occupied words, with lane 31 zero. For each
  output word and label the plan specifies source row, two source
  words, shift, cyclic wrap length and a final valid-bit mask.
  The map is a union-preserving composition of shifts, masks and OR.
  The device compares **every singleton at every label** to addition
  in the host product table for each group. Consequently the test
  covers translation of any support, including incomplete last words.
* One full warp handles a parent. All lanes participate in the shuffles,
  reductions and ballots. Distinct live keys encode the size in the
  high bits and the label below 192 in the low byte. Six words hold
  the candidate set. The rank among set bits uses a prefix popcount.
  Parent-local shared storage has one disjoint row per warp. Atomic
  increments assign distinct child slots. Each launch processes at
  most $2^{21}$ parents and tests at most $192\cdot 2^{21}<2^{32}$
  extensions. All long totals are Python integers.
* Each depth has disjoint bounded storage. If the number produced
  exceeds capacity, **none** of that launch's partial output or counters
  is used to close a case. Retry a smaller input prefix, leaving the
  parent array untouched. A full child array is recursively consumed
  before reuse. The driver checks reads per launch, total trials,
  separate accepted and consumed counts at every depth, and emptiness
  at the final depth. Device errors raise exceptions. The allocated
  arrays total 1,024,549,008 bytes. A single device context is used.
* [Tests](evidence/gpu_tests.log) match integer-mask Python recursion
  in both node and trial counts at every depth on 13 products. The
  order-49 control deliberately shrinks storage so that retries occur.
  Each test also has a damaged profile, and six cyclic targets are
  deliberately too low. For **each production group**, a first run
  with the three-term boundary changed to 8 must signal failure at
  depth 3. The clean run repeats the singleton check, restores the
  boundary to 5, checks every third-term trial count against the CPU
  root masks, and records the source hashes and full depth vectors in
  [the ledger](evidence/gpu_proofs.jsonl).

Run the controls with `python -B gpu_audit.py --tests` on the specified
Windows CUDA 12.9 / SM 120 installation, then `python -B gpu_jobs.py`.
Use a copy with an empty output ledger for a fresh run. Existing
records are resumable only with unchanged source hashes. A single
group can be run with `python -B gpu_audit.py 2x98`. Counts from
different branch orders need not agree. The checked assertion is the
absence of a least failure for the same target and group.

## Second traversal

[The alternate kernel](cross/gpu_rows.cu) runs only after the primary
process exits. [Its host code](gpu_second.py) builds coordinates by
Cartesian products, uses the opposite orientation on every two-element
sign class, changes the tie order and computes the least unordered
pair by union–find. Each edge of this union–find comes from an invertible
coordinate scaling or a well-defined shear with inverse obtained by
subtraction. Taking the smallest root preserves the minimality argument.
Here the insertion test counts the old support plus the new points of
the translate. It checks uniqueness on the side **containing** the new
letter. Its saved unique set is $(U\cup V)\setminus(S\cap T)$, equivalent
to the first update because $U\subseteq S$ and $V\subseteq T$.
It uses 64-bit concatenation and shifts, a different candidate compaction,
and butterfly minima. The valid bits of a final partial word are checked
by the same exhaustive singleton criterion as before.

The two runs share the CUDA allocation, depth buffering, proof criterion
and small Python oracle. The second recomputes every required-cardinality
entry by explicitly listing all future sizes. It runs all 13 CPU controls
again with its own order and repeats the damaged-profile tests before
writing [per-group results](evidence/device_cross.jsonl). This constitutes
a second traversal and a separate device implementation, with the shared
host code as a common dependency.
