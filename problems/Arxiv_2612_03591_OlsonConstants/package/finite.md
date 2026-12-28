# Finite exclusions checked by the Lean kernel

The results in this chapter use the ordinary Lean kernel throughout.
The main statements are `Exhaust.Orbit.conclusions_through79` and
`Exhaust.Orbit.cyclic_through79` in [Through79.lean](Through79.lean).
They cover every finite abelian group of order at most 79 with the
definitions of the [specification](specification/OlsonConstants.lean.txt). The separate CPU
calculation in [solution.md](solution.md) extends much further.

## From an arbitrary type to integer labels

By `AddCommGroup.equiv_directSum_zmod_of_finite` a finite abelian group
is additively equivalent to a direct sum of cyclic groups of prime-power
order. Discard trivial factors and sort the remaining orders in
nondecreasing order. This is a list $f$ of elementary divisors.
For instance the two lists for order 12 are $[2,2,3]$ and $[3,4]$.
The Lean test uses this convention independently of the invariant
factors in the CPU tables.

Encode digits with the first digit least significant. The label
function $c$ is injective, satisfies $c(0)=0$ and takes values less
than $n=\prod f$. Writing $d$ for the first order, subtraction of
integer labels first gives the digit
\[
 ((x\bmod d)+d-(y\bmod d))\bmod d
\]
and continues with the remaining list and inputs
$\lfloor x/d\rfloor,\lfloor y/d\rfloor$. This is `subIndex`.
[Radix.lean](Radix.lean) gives the list and proves this rule for all
differences. [Factors.lean](Factors.lean) proves that recursively
listing all allowed divisors in increasing or equal order includes
the resulting list. The depth bound $n$ suffices since a list whose
entries are all at least two satisfies $1+\operatorname{length}(f)
\le\prod f$.

## Two masks with checked translations

Use the representative of $\{x,-x\}$ of smaller label, with the
involution itself when the labels agree. For each direction the
routine `guess` produces a row consisting of its label and operations
on bit sets. One operation shifts right, shifts left and masks the
output. Take the bitwise union of the outputs for the row. There is
an explicit check for every output position $y$ that the list of
source positions consists of exactly the label of $y-x$. The check
also requires the presence of every nonzero representative.
Correctness of the generator of the operations is unnecessary.
See [Mask.lean](Mask.lean).

For a prefix use a bit set $a$ for the support of all sums, and $u$
for those with exactly one representation. Both start at $1$.
Let $b$ and $v$ be the respective translates for the next direction.
If it is taken, the new masks are
\[
  a\lor b,\qquad (u\lor v)\land(a\mathbin{\mathrm{xor}} b).
\]
The representations split according to whether this term was used.
A free set uses distinct directions and every prefix of its
representatives has a unique sum, since changing the signs back
just translates and permutes the subset sums. The recursion either
skips or takes a row. It suffices to follow the branch of a
hypothetical free set until all its terms are used. On that branch
$u$ never vanishes and the remaining number of required positions
never exceeds the length of the list. This proves soundness of a
successful exclusion by [Traverse.lean](Traverse.lean).

## Parallel evaluation by natural-number operations

The larger checks use adjacent blocks of $n$ bits. A choice among
the first $d$ rows has an index $j<2^d$ and uses positions
$nj,\ldots,nj+n-1$. To double the number of blocks, copy the old
states into the lower half and put the states taking the additional
row in the upper half. At the same time generate masks for the blocks
at each cardinality. A shift mask is repeated in each block with
low bits removed where the source of a left shift would have a
negative index. The check of each source then ensures that every
read stays in its own block.

[Spread.lean](Spread.lean) and [Panel.lean](Panel.lean) give the
bit identities. [Block.lean](Block.lean) locates the state for any
hypothetical free set's choices in the first $d$ rows. The remaining
recursion works on all blocks simultaneously. If the count still
needed from the initial rows is $t$, the test at the leaf is that
the intersection of the uniqueness mask with the cardinality-$t$
mask vanishes. [Sweep.lean](Sweep.lean) proves that the block for
a free set would prevent this. [Packed.lean](Packed.lean) combines
the two parts. If all labels are their own negatives, the simpler
bound $2^{|A|}\le n$ follows by distinct subset sums and is also
available in [AllTwo.lean](AllTwo.lean).

## Finite cases and strictness

* Through 5 use $2|A|\le n$.
* From 6 to 31 evaluate the ordinary search with `decide +kernel`.
  At 25 exclude size 8 in all types and also 7 for $[5,5]$.
  The other list, $[25]$, forces cyclicity by the injective label
  homomorphism into $C_{25}$. See [SmallOrder.lean](SmallOrder.lean).
* At 32, 33, 35, 36, 40, 42 and 45 use the parallel search.
* For the other orders through 47 use the field bound at primes,
  the twice-prime bound, the $3p$ bound at 39 and the $4p$ bound at
  44. [Shortcuts.lean](Shortcuts.lean) checks the rounding and
  [FiniteCut.lean](FiniteCut.lean) checks the list of cases.

## Changing the labels to fix a pair

The third search uses the same masks and two extra bounds. A table
provides a priority for each ordered pair of sign representatives.
Take a free set $A$ of the size to exclude, at least two. Choose a
labelling and an ordered pair of distinct members of $A$ minimizing
the priority over **all** labellings for the fixed factor list and
all such pairs. A label change table is accepted only if it carries
zero to zero, has trivial kernel, stays in range and preserves
subtraction at every pair of labels. Composing it with a labelling
gives another labelling. The sign representative after this change is
the smaller of the transformed label and its negative, even if we
started with the representative of the other sign.

Thus we can skip an ordered pair if reversing it or performing any
of the checked changes strictly decreases its priority. If its score
is $b$, the remaining directions have to be compatible with both
members and with each other. Compatibility means distinct labels
with both ordered priorities at least $b$. No transitivity or
completeness property of the supplied list of changes is needed.
See [Renumber.lean](Renumber.lean) and [PairCheck.lean](PairCheck.lean).
A separate test in [ChangeDigits.lean](ChangeDigits.lean) permits a
different digit system of the same order after certifying the
change by subtraction again.

For a prefix $P$ and $k$ remaining terms the two necessary conditions
in [Viable.lean](Viable.lean) are
\[
 u\ne0,\qquad \operatorname{population}(n,a)+
     \texttt{Tariffs.proposed}(k)\le n+1.
\]
Indeed, changing signs preserves support size and
$M(P)+M(A\setminus P)\le M(A)+1$. The support bound for $k$ terms
is already proved in Lean. The population calculation truncates to
$n$ bits and adds counts from adjacent blocks of one, two, then four
bits. Each byte then counts its own bits. Reducing the result modulo
255 yields a lower bound on the sum of the bytes since
$256\equiv1\bmod255$. [TileCounter.lean](TileCounter.lean) and
[Population.lean](Population.lean) prove the arithmetic, including
a check on all 256 possible individual bytes.

[RowSearch.lean](RowSearch.lean) scans the available rows in order.
A row failing either necessary condition after insertion is discarded.
Other rows are retained for later branches. When taking the current
row, recurse only on compatible retained rows from earlier in the scan.
For any completion take its last row in scan order. All its other rows
have been retained because every subchoice is still part of the same
free set. The length tests are therefore safe. The exclusion function
returns false when no further terms are required.

For larger computations we partition the search at a third term.
Among the remaining directions choose one of maximal key and keep,
for the other positions, those compatible directions of key no
larger. Ties cause no loss. [Third.lean](Third.lean) lists these
tasks. [Segments.lean](Segments.lean) and [ClosedChunks.lean](ClosedChunks.lean)
check that the separately proved runs cover the entire list.
The Python generator [orbit_tables.py](orbit_tables.py) reconstructs
the tables and division into runs. The Lean proofs verify the input
conditions and each exclusion by kernel reduction.

## Cases above 47

[ExtendCut.lean](ExtendCut.lean) covers orders 48 through 63.
The pair search excludes size 10 at 48, 49, 50, 51 and size 11 at
54, 55, 56, 60, 63. At 48 and 56 the types with elementary binary
part use the binary factor bounds in [LabelBounds.lean](LabelBounds.lean).
The other orders in this interval are primes, twice primes, 52 and
57. For the last two use the $4p$ and $3p$ results respectively.
None of these orders is an odd $25T_s$.

[Through69.lean](Through69.lean) and [Through79.lean](Through79.lean)
extend this result. At 64 the prime-power bound covers six of the
eleven types. The remaining five use the pair search. The further
orders with explicit tables are 65, 66, 70, 72, 75, 77 and 78.
In particular [Order75.lean](Order75.lean) excludes size 12 for
$C_3\times C_5\times C_5$ and size 13 for the cyclic type. The
prime cases are 67, 71, 73 and 79. The remaining cases use the
$4p$ estimate at 68 and 76, the $3p$ estimate at 69 and the
twice-prime estimate at 74.

The larger tables use a second implementation of the recursion.
[Frame.lean](Frame.lean) packs independent states into blocks of
288 bits. [VectorSearch.lean](VectorSearch.lean) proves that a
possible completion prevents a successful exclusion. A partition
tree may divide the work further. At a fork either skip the first
row or take it, extend the state and retain compatible rows.
[TreeCoverage.lean](TreeCoverage.lean) proves that an actual
completion survives at some leaf. [GuideSlices.lean](GuideSlices.lean)
joins adjacent intervals of the resulting list. Thus an untrusted
choice of where to split the work cannot justify dropping a case.

Four further size-13 exclusions have been checked at order 80 for
the lists $[2,2,2,2,5]$, $[2,2,4,5]$, $[2,5,8]$ and $[4,4,5]$.
The list $[5,16]$ is outside this batch. All five types are covered
by the separate CPU calculation.

[FiniteInputs.lean](FiniteInputs.lean) combines this result with the
[large-set estimates](formal.md). Its hypotheses for the universal
statements and stronger cyclic formula are exclusions at orders
80 through 323 and 324 through 4,557. The computations and arguments
discharging these two hypotheses in the paper remain separate from
the kernel proof.
