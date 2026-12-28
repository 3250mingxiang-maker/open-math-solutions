# Olson constants for general finite abelian group orders

**Status — CANDIDATE_PAPER_PROOF.** The following argument gives affirmative answers to both questions for all finite abelian groups. It combines a mathematical proof with exhaustive computations and exact arithmetic checks. It requires independent blind review before publication. The Lean formalization covers part of the argument. No counterexample was found.

## What is established in this attempt

* **Finite search.** The new CPU calculation excludes counterexamples to both statements for every abelian group of order $1\le n\le323$. This covers 643 isomorphism types. Of these, 596 use an exhaustive support search, 41 use a prime-power generator bound, and 6 have order at most 5. The searches used 2,294,218,642,861 extension trials on the recorded build. The machine-readable results are in [orders.jsonl](orders.jsonl).
* **Exact maxima.** For every one of the 372 types through order 192, [maxima.jsonl](maxima.jsonl) gives the maximum size $d(G)$ of a zero-sum free set, a lower witness, and the method used to exclude size $d(G)+1$. The two types absent from the old noncyclic completion log have $d(C_2^5\times C_6)=11$ and $d(C_2^4\times C_{12})=15$. Thus their Olson constants are 12 and 16. Of the 180 noncyclic types in this interval, 119 tie their cyclic comparison group. None exceeds it.
* **Effective proof.** The [large-set argument](effective.md) gives both statements at $n\ge4{,}558$. For $324\le n\le4{,}557$ the [projection argument](projection.md), [binary-factor estimates](involutions.md), [fixed-order descent](descent.md) and [first few deletions](cubes.md) cover all 9,321 isomorphism types. This is a paper proof with deterministic computations. It awaits independent refereeing.
* **Exact results in Lean.** Both assertions hold for all abelian groups of orders through **79** and from **4,558** onwards. [Through79.lean](Through79.lean) proves the [finite exclusions](finite.md). [SharpProof.lean](SharpProof.lean) proves the [sharp estimates](formal.md) of Section 4 for every set size at least **96**. Neither theorem has a computational hypothesis.
* **Uniform bounds in Lean.** The [unconditional estimates](leading.md) imply $m\le\sqrt{2M}+14\lceil\sqrt m\rceil$ for a free $m$-set with $M$ subset sums including zero. For any positive integer $t$ and $n\ge(30t+1)^4$, the Olson constant is strictly below $(1+1/t)\min(\lfloor\sqrt{2n}\rfloor,\mathrm{Ol}(C_n))$.
* **Formal results.** Lean checks the prime-power bounds, the polynomial estimates over fields, both statements for every abelian group of order $3p$ or $4p$ with $p$ an odd prime, both statements for $C_2^3$ times any field of odd order, and a covering bound for a binary factor combined with an odd prime-power group, both statements for $C_2^r\times C_3$ for $r\ge4$, the exceptional cyclic construction, the support identities behind pruning, the deletion and word-counting inequalities, the numerical steps of restoration, and the reductions to the exact targets. See [lean.log](lean.log).

For a free set of size $m$ the kernel also checks $m(m+1)\le 2n+2$ at orders $n=3p$ for primes $p\ge3$, $5p$ for primes $p\ge7$, and $7p$ for primes $p\ge11$. See [Triple.lean](Triple.lean), [QuotientFive.lean](QuotientFive.lean) and [QuotientSeven.lean](QuotientSeven.lean). [RowProfile.lean](RowProfile.lean) formalizes the row inequality for a prime kernel. Four additional order-80 exclusions are detailed in [finite.md](finite.md).

The proposed stronger conclusion is an exact formula for the cyclic Olson constant at every order. There is also strict inequality in Subocz's conjecture for every noncyclic group of odd order $25T_s$. Section 1 gives the formula and lower witnesses. Sections 2–4 give the upper bound. The hypotheses in [FiniteInputs.lean](FiniteInputs.lean) identify what remains for an end-to-end Lean proof, namely the exclusions at orders 80 through 323 and 324 through 4,557. No further large-size or asymptotic hypothesis is needed.

## 1. Exact problem and rounding

Write $C_n=\mathbb Z/n\mathbb Z$, $T_k=k(k+1)/2$, and $n=|G|$. The definitions in [Partial.lean](Partial.lean) match the [supplied specification](original.lean). We use *free* for zero-sum free. The empty subset is allowed as a set of terms. The forbidden event is a **nonempty** subset summing to zero.

Freedom passes to subsets. Thus $\mathrm{Ol}(G)=d(G)+1$ with the specification's least-size convention. Every free set of size $k$ satisfies $k<\mathrm{Ol}(G)$, while there is no free set of size $d(G)+1$. The Erdős assertion is equivalent to $k^2<2n$ for every free $k$-set, including when $2n$ is a square. Subocz asks for $d(G)\le d(C_n)$. In particular, a single exclusion at size $k+1$, together with $k^2<2n$ and a free cyclic $k$-set, certifies both assertions for $G$.

### Cyclic lower witnesses

Put $t=\lfloor\sqrt{2n-1}\rfloor$, computed by an integer square root. The following rules give a size $d_0(n)$ realized in $C_n$. Up to order 5 the sizes are $0,1,1,2,2$ in increasing order. For $n\ge6$ the rules give $t$ unless the last rule applies.

1. For $n=2m$ use $m$ and then the first $t-1$ terms of $1,m+1,2,m+2,\ldots$. Modulo $m$ the sum of the positive heights is $\lfloor t^2/4\rfloor<m$. No nonempty choice of these terms has sum zero modulo $m$. The kernel term alone is nonzero.
2. For odd $n$ with $T_t<n$, use $1,\ldots,t$. If $T_t\in\{n,n+1\}$, use $-2,1,3,\ldots,t$. The positive part has sum at most $n-1$ and has no subset of sum 2. The labels are distinct for these orders.
3. At an odd order $n=25T_s$, $s\ge1$, take $m=n/5=5T_s$. Use $m,2m$ and all five lifts $i+jm$ for $1\le i\le s$ and $0\le j<5$. Here $t=5s+2$ and $T_t=n+3$. Modulo $m$, only the empty and full selections of exterior terms have sum zero. The full exterior sum is $m$ modulo $5m$. Adding any selection of the two kernel terms keeps it nonzero. The kernel terms alone are free. The lifts are distinct because $s<m$. This argument works for every positive $s$, including even orders where rule 1 already suffices.
4. In the remaining odd cases $d_0(n)=t-1$. Use $1,\ldots,t-1$, since $T_{t-1}<n$.

Thus $d_0(n)^2<2n$. In the main finite table the excluded size is $d_0(n)+1$, except that noncyclic groups at the two odd exceptional orders 25 and 75 are tested at the stronger size $d_0(n)$. The cyclic rows give $d(C_n)=d_0(n)$ throughout the range. The small cases use inverse pairs and the zero sum of the three nonzero elements of $C_2^2$. For prime-power groups $G=\prod_i C_{p^{a_i}}$, the sufficient bound $d(G)\le\sum_i(p^{a_i}-1)$ follows from `Bounds.generated_bound`, taking the coordinate generators. Only strict exclusions from this bound are used.

## 2. Exhaustive search with signed representatives

### What an exclusion tests

Let $S(B)$ be all subset sums, **including zero from the empty subset**, and write $M(B)=|S(B)|$. If $A=P\sqcup C$ is free then
$$
M(A)\ge M(P)+M(C)-1.
$$
This is the unique-zero instance of the Scherk sumset bound. The versions needed here are `Support.zero_sumset_card` and `Support.prefix_card` in Lean. For completeness, let $X=S(P)$ and $Y=S(C)$. Both contain zero, which is uniquely represented in $X+Y$. Induct on $|Y|$, starting with $Y=\{0\}$. For $a\in Y$ nonzero there is $x\in X$ with $x+a\notin X$, since otherwise $X+a=X$ would contain zero. Set $Z=\{y\in Y:x+y\in X\}$ and $W=X\cup(x+Y)$. Then $0\in Z\subsetneq Y$, $|W|+|Z|=|X|+|Y|$ and $W+Z\subseteq X+Y$. Zero is still unique, since $(x+y)+z=0$ with $z\in Z$ would give $(x+z)+y=0$ with $x+z\in X$, forcing $y=0$, then $z=0$. Apply induction to $W,Z$.

For a requested excluded size $k$ define
$$
f(0)=0,\qquad
f(i)=\lfloor i^2/2\rfloor+\mathbf 1_{i\notin\{4,7\}}\quad(0<i<k),
\qquad f(k)=n.
$$
Policies 1 to 4 test **all** assertions $M(A)>f(i)$ for free sets of sizes $1\le i\le k$ in this one group. No global conjecture about minimum support sizes is an input. If any assertion fails, take a witness of smallest size $j$. For every nonempty prefix $P\subseteq A$ of size $r$,
$$
M(P)\le f(j)-f(j-r).
$$
Indeed $M(A\setminus P)\ge f(j-r)+1$ by minimality or by the empty-set convention. The case $r=j$ is included. This is the content of `Support.prune`. For each depth $r$ and support size $s$ precompute the least $j-r$ satisfying this inequality among $r\le j\le k$, or infinity. This is `need[r][s]`. The largest locally feasible $s$ is `cut[r]`. After one extension, a previous lower bound $b$ on how many positions are still required gives a new lower bound $b-1$. Take the maximum of that and the new entry of `need`.

If a free $k$-set exists it violates $M(A)>n$, so a successful simultaneous exclusion proves its nonexistence. A failure at a smaller profile entry would require separate investigation. The driver stops and reconstructs the witness in that event.

### Removing signs without losing a free set

A free set contains neither zero nor a pair of distinct opposites. Represent each nonzero orbit $\{x,-x\}$ by one element, with involutions allowed once. For an index set $R$ of negated positions, a subset $I$ in the new signing has sum
$$
\sigma(I\mathbin{\triangle} R)-\sigma(R)
$$
in terms of the original representatives. Thus support size is unchanged, and some signing is free exactly when some group element has exactly one subset representation. The negative positions are that unique representing subset. This equivalence applies also to every prefix.

Keep two bit sets $S$ and $U$ of all sums and uniquely represented sums. On appending $x$, put $T=x+S$. The exact update is
$$
S'=S\cup T,\qquad U'=(U\setminus T)\cup ((x+U)\setminus S).
$$
The two classes of representations differ by whether $x$ is used. If $U'$ is empty no extension can ever have a unique representation. Two distinct sign classes always give four distinct sums including the empty sum. These facts explain the starting state and the update in [search.cpp](search.cpp). See [Support.lean](Support.lean) for the formal subset toggling and counting arguments.

### Symmetries and completeness of the recursion

The order of sign classes is fixed by order of the group element and a deterministic integer permutation. Coordinate units and maps adding $(d_i/\gcd(d_i,d_j))x_j$ to coordinate $i$ are automorphisms of $\prod C_{d_i}$. The shear is well defined on $C_{d_j}$ and has an inverse with the opposite sign. These maps permute sign classes. Union-find stores the smallest unordered pair in each orbit under the generated subgroup, allowing repeated pairs to encode singletons. A subgroup suffices.

In the orbit of a putative smallest violation choose the lexicographically first sorted list of classes. Its first class and first pair must be minimal in their respective orbits. Moreover **every** pair in the list has orbit minimum at least the first pair. Otherwise a single automorphism gives a lexicographically smaller list. Enumerating just these anchors and imposing the pair masks therefore retains a witness. Sizes 1 and 2 cannot violate this profile.

At a node, every individual extension in a surviving solution must pass the support and uniqueness tests. Put the viable options in any order and branch on the **last** option in the solution in that order. The child only needs earlier viable options compatible with this last option, even when the order depends on the node. If fewer than the required number can remain the branch is empty. The check during scanning counts all earlier viable options and every untested one. At depth $k$ the test $s\le f(k)=n$ necessarily triggers for a surviving set. This proves completeness by following the smallest violation. The ordering and choice of seed change the work but preserve the decision.

The solver uses exact integer bit operations. Its accelerated shifts are permutations and disjoint masks of bits. On every group it compares all singleton translations against the coordinate addition table. A portable scalar path translates one element at a time. The scalar path also avoids padding constraints in the accelerated representation. The main enumeration [census.py](census.py) recursively lists invariant factors in divisibility order. The [independent checker](independent.py) generates integer partitions of prime exponents, then aligns the corresponding prime powers from the right. Thus both enumerate the finite abelian groups once by the structure theorem.

### A second way to choose representatives

For new batches above order 256, [rotation.hpp](rotation.hpp) can replace the search over first pairs. It uses the same support update and profile. The following rotation argument works even when the sign classes have different orbit lengths.

Fix an automorphism $g$ obtained by composing the generators above. Let its permutation on the sign classes have $d$ cycles, numbered $b=0,\ldots,d-1$. Write the cycle of index $b$ as $(x_{b,i})_{i\bmod \ell_b}$, in the order of application of $g$. On a periodic integer time axis, let class $x_{b,i}$ occur at times $b+di\bmod d\ell_b$. For a putative smallest violation of size $j$, put mass $d\ell_b$ at a tick precisely when its class is in the violation. Each selected class contributes one unit of mass per tick on average. A common period exists since there are finitely many cycles.

Subtract $j$ at every tick. The cumulative sum over a period is zero. Start at a tick where the cumulative sum **just before the tick** is minimal. The class there must be selected, since otherwise the next cumulative sum would be lower. Every interval of $t$ ticks from this start, excluding the right endpoint, now has mass at least $jt$ in the original weights. Translating time by a multiple of $d$ applies a power of the automorphism. So it suffices to start at the zeroth class of each cycle.

The recursion decides whether to take a class at its first occurrence. A skipped class contributes nothing at any later time. A selected class contributes its full weight on every recurrence. Just before a proposed new class at relative time $t>0$, the mass already received, divided by $t$ and rounded down, bounds $j$ from above. Apply this same test before each intervening repeat and keep the smallest upper bound seen. A failure rules out the proposed class and all later first choices with this prefix. The lower bound for $j$ comes from `need` as before. For a current upper limit $J$, the support bound at size $r$ is $\max_{r\le i\le J}(f(i)-f(i-r))$. This retains a path to the rotated smallest violation through all its first occurrences. No common period needs to be computed.

The driver uses policy 1 for the original pair search through 256, policy 4 for orders 257 through 309 and policy 5 from 310 onward. Policy 4 tries compositions of the automorphism generators and chooses the permutation with the fewest cycles found. For noncyclic groups with at least 18 cycles it falls back to policy 1. Policy 3 forces the rotation method in the comparison tests. These choices only affect runtime.


### A second bound for a search at one fixed size

For the largest orders we can first verify a shorter support profile
and then search directly for size $k$. Policy 5 of [search.cpp](search.cpp)
uses the profile through $s=k-7$. For this first phase the last entry
is the indicated quadratic profile value $f(s)$, with no replacement
by $n$. After depth eight in the rotation search we may drop the
remaining time conditions, retaining the lower and upper bounds for
the final cardinality obtained so far. Enumerate the remaining classes
in the order of their new support sizes, as in the pair search.
This relaxation preserves the branch containing a violation.

For the second phase let $l(j)=f(j)$ for $0\le j\le s$ and $l(j)=j$
for $j>s$. A free set of size $j$ has support at least $1+l(j)$ by
the verified shorter profile or by partial sums. For a nonempty
$r$-prefix $P$ of a free $k$-set $A$, put $C=A\setminus P$.
The preceding Scherk argument gives
\[
 M(P)\le n-l(k-r).
\]
Call this the first bound. Write $a=-\sigma(A)$. The indexed list
$A$ followed by $a$ sums to zero and has no nonempty proper zero sum.
Indeed such a zero sum or its complement would lie in $A$.
If $a\notin C$, then $C$ with $a$ added is a free **set** of size
$k+1-r$. Its negated support can meet $S(P)$ only at zero and
$\sigma(P)$. Hence we obtain a second bound
\[
 M(P)\le n+1-l(k+1-r).
\]
The completion and intersection arguments are formalized in
[Augment.lean](Augment.lean).

[frontier.hpp](frontier.hpp) begins with the rotation search using
the first bound alone, or directly with the orbit pairs when there
are many cycles. When the rotation method switches to freely ordering
the remaining classes at depth eight, all positions outside the
prefix are still available if they belonged to the solution.
In either search an ordinary branching step keeps all individually
viable extensions satisfying the first bound. At least one extension
must satisfy both bounds. Indeed, if $a$ is among the remaining
terms take it next, and otherwise any remaining term works.
We may branch on the last surviving class in support order.

If a prefix violates the second bound then $a$ must still occur
among the remaining terms. Try **each** surviving class satisfying
both bounds as the next term, with all other compatible survivors
available regardless of order. On the branch taking the actual $a$,
both bounds apply from then on. Thus we can enforce both throughout
each such branch without marking a specific sign. All support sizes
are invariant under a change of signs. As before the terminal test
requires a uniquely represented sum. Policy 6 forces the pair
initialization of this second phase in the cross-checks.

### Independent verification of the small groups used in the proof

The verification in [audit_small.py](audit_small.py) and
[audit_small.cpp](audit_small.cpp) imports no other submission code.
It enumerates all 372 types through order 192, using the successive
ratios of invariant factors. It reads only the proposed sizes $d$
from the maximum table. For each type it rules out a free $(d+1)$-set
and simultaneously proves all the smaller support bounds above. This
proves (8) of [effective.md](effective.md) for all types, including the
prime powers. The test includes the empty group of factors for the
group of order one.

Here directions have the **larger** integer label of their two signs,
and the smallest cyclic factor varies fastest. The code works with
two sets $S$ and $B$ of sums represented at least once and at least
twice respectively. On adding a direction $x$ the update is
\[
 S'=S\cup(x+S),\qquad B'=B\cup(x+B)\cup(S\cap(x+S)).
\]
A signing can be free precisely if $S'\ne B'$. The translation of
a set is a disjoint union of shifts on the labels with a common
integer displacement. Through order 128 a single 128-bit word suffices.
For orders 129 to 192 use two such words, handling shifts by zero and
displacements at least 128 separately. No individual word is shifted
by its width. The program checks all one-point translations and verifies
that at most 128 directions are needed on each instance.

To remove symmetry the program verifies the entire addition table
for each proposed permutation. It traverses the orbits of increasing
triples of directions by applying these permutations and sorting.
For a smallest violation of size at least three take its first three
directions after minimizing the sorted list in its orbit. These form
an orbit-minimal triple, and the minimum of the orbit of **any**
triple in the list must be at least that first triple. Fix the
first triple and enforce the condition on all triples meeting it.
The other triples need no check. The cases of sizes one and two
are treated directly.

During recursion a bit mask keeps possible sizes $j$ of a smallest
violation. At every step remove the sizes for which the current
support exceeds $f(j)-f(j-r)$ or there are too few available positions.
For each remaining viable direction compute the new support, second
set and mask. As in the completeness argument above, a solution can
be followed by choosing its last viable direction in the sorted
order and keeping earlier ones for the rest.

The first 247 exclusions visited 92,408 initial triples and made
1,119,511,434 further extension tests. The other 125 visited 214,855
triples and made 56,207,642,857 tests. A second run in each nontrivial
group lowers the excluded size to $d$. For $d\ge4$ a third test
also damages a smaller support bound. All 731 false assertions
produced witnesses. The Python program recovers the signs by
listing every subset, then checks freeness with direct coordinate
addition. No witness or recorded trial count is used to speed up
the exclusions.

### Exact maxima and the two missing groups

[maxima.py](maxima.py) treats the earlier `census.jsonl` and `noncyclic.jsonl` as sources of lower witnesses. It verifies them again and uses the new exclusions. For 313 types the main upper bound is already sharp, 15 further types use the prime-power bound, 7 use the specialized search below, and 37 require a new, stricter support search. Those 37 searches take 17,490,004,614 extension trials on the recorded build. The archive's CUDA engine referenced a source file unavailable in the handoff. The new run has no dependency on that engine, its logs, or any old upper count.

[binary.cpp](binary.cpp) computes maxima by a second recursion for $\mathbb F_2^r\times C_q$, $q=3,5,12$. It uses the same exact uniqueness update, with no support profile. Represent a sign class by $(v,t)$ with binary row $v$ and $0\le t\le\lfloor q/2\rfloor$. Row masks have the most significant bit at $t=0$. Within a group orbit choose the lexicographically greatest sequence of row masks, with rows in increasing integer order. The recursion visits positions in this order and drops extensions with no unique sum. Its only size cutoff counts the remaining individual options against the best actual set already found.

For a power of two $p$ indexing a binary basis vector, the first $p$ rows can be fixed while sending that vector to any $w\ge p$. Indeed $w$ lies outside the span of the lower basis vectors. Extend the independent vectors to a basis. Thus the block of rows $p+j$, $0\le j<p$, dominates lexicographically the block of rows $w\mathbin{\mathrm{xor}}j$. If there is a row above the first $p$ rows then row $p$ must be occupied. Therefore the next row cannot skip a new binary pivot. A partial test compares only completed left rows with lower bounds for right rows, so no future completion can undo a strict failure.

For $q=12$ there are three additional reductions.

* A homomorphism to the subgroup $\{0,6\}$ added to the cyclic coordinate can reverse the seven bits $t\leftrightarrow6-t$ on the compared block, fixing all lower rows. A new pivot therefore starts at $t\le3$.
* Adding $(t\bmod2)u$ to the binary coordinate moves any chosen odd position to row zero, fixing all even positions.
* Multiplication of the cyclic coordinate by 5 interchanges classes 1 and 5 and fixes the even classes. If an odd unit occurs, row zero must have class 1. If only odd class 3 occurs, that class must appear in row zero.

These comparisons use invertible maps. A lexicographically greatest representative under the subgroup they generate meets all conditions simultaneously. [binary.py](binary.py) recovers a free signing, converts the odd cyclic factor by the Chinese remainder theorem, and checks every subset of the returned witness in invariant-factor coordinates. A second build with `-DBASIC` disables these extra cyclic-coordinate comparisons. Running it at $(r,q)=(4,12)$ still gave maximum 15, with 7,948,710,115 extension trials.

For all data files a label $a$ has coordinate $\lfloor a/\prod_{j<i}d_j\rfloor\bmod d_i$ in factor $i$. The two new witnesses have the following labels.

| Group | Free labels |
|---|---|
| $C_2^5\times C_6$ | 1, 58, 68, 72, 80, 92, 130, 131, 160, 172, 180 |
| $C_2^4\times C_{12}$ | 1, 2, 4, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26 |

## 3. A mixed-prime bound and an independent proof at order 192

Let $P$ be generated by $b_j$ with $p^{a_j}b_j=0$, for a single odd prime $p$. Write $R=\sum_j(p^{a_j}-1)$. For any free set of $k$ terms $(u_i,v_i)$ in $\mathbb F_2^r\times P$ we obtain
$$
2^k\le 2^r\sum_{j=0}^R {k\choose j}.
$$
The proof also works for free sequences, since it treats positions as distinct indices.

Use the group algebra $\mathbb F_p[P]$ with basis $[v]$. Products of more than $R$ factors $1-[v]$ vanish. Indeed each factor belongs to the ideal generated by $1-[b_j]$ by the sum and inverse identities for $1-[v]$, and $(1-[b_j])^{p^{a_j}}=0$ by Frobenius. This is also a consequence of the indexed product lemma in [Partial.lean](Partial.lean).

Fix signs $z_i\in\{\pm1\}$ in $\mathbb F_p$. Sum the coefficient of $[0]$ in
$$
\prod_i(1+z_i(-1)^{\langle t,u_i\rangle}[v_i])
$$
over $t\in\mathbb F_2^r$. Only subsets whose $P$-sum is zero occur, and the character sum cancels every term with nonzero binary sum. Freedom leaves just the empty subset, giving $2^r\ne0$ in $\mathbb F_p$. For some $t$ the product is nonzero, so at most $R$ signs differ from $(-1)^{\langle t,u_i\rangle}$. The $2^k$ sign vectors are covered by $2^r$ Hamming balls of radius $R$, giving the formula. [Cover.lean](Cover.lean) formalizes this argument using coordinate sign products, including the counting step.

For $P=C_3$ we have $R=2$. At $k=2r+2$ the inequality fails for $r\ge4$, because
$2^{r+2}>1+(2r+2)+\binom{2r+2}{2}$. Since a larger free set would contain one of this size, $d(G)\le2r+1$. Also $(2r+1)(2r+2)<6\cdot2^r$. Both numerical inequalities follow by induction starting at 4. Thus even the ordinary triangular construction suffices for Subocz in this family.

### Sharpening the first missing maximum without a search

Suppose there are 12 free terms in $C_2^6\times C_3$. Regarding membership as a vector in $\mathbb F_2^{12}$, the kernel of the binary projection has dimension at least six. Restrict to any six-dimensional subspace $V$ of that kernel. The $C_3$-sum $F(y)$ of the indicated subset is nonzero for all $y\in V\setminus\{0\}$, and $F(0)=0$.

Work over $\mathbb F_3$. Write $\chi_a(y)=(-1)^{a(y)}$ for a binary linear functional $a\in V^*$. Each membership bit is $(1-\chi_a)/2$, so after combining equal characters
$$
F=\sum_{a\in D} b_a\chi_a,\qquad |D|\le13,\qquad b_a=\pm1.
$$
The identity $F^2=1-\mathbf1_{\{0\}}$ is an identity of functions on $V$. The characters form a basis by orthogonality, and $\mathbf1_{\{0\}}=64^{-1}\sum_a\chi_a=\sum_a\chi_a$ in this field. The constant coefficient gives $|D|\equiv0\bmod3$. Each of the 63 nonzero functionals $w$ must occur as a sum of two distinct elements of $D$, and its unordered pairs satisfy
$$
\sum_{\{a,b\}\subseteq D,\ a+b=w} b_a b_b=1\quad\text{in }\mathbb F_3 .
$$
Thus $\binom{|D|}{2}\ge63$ and $|D|=12$. There are 66 pairs and only three in excess of one per target. At most six pairs belong to multiply represented targets. A pair of opposite signs must be among them, yet any nonconstant sign pattern has at least eleven opposite-sign pairs. All signs are therefore equal.

Every target now has multiplicity 1 modulo 3. The three extra pairs force exactly one target with four pairs, all others occurring once. But two distinct pairs $a+b=c+d$ use four distinct labels and give the different repeated target $a+c=b+d$. This contradiction proves $d(C_2^6\times C_3)\le11$, matching the checked witness under $C_2\times C_3\simeq C_6$. This sharper argument is a paper proof.

### Prime subgroups and a projection test

The separate [projection argument](projection.md) treats an order-$p$ subgroup as the field of offsets within the cosets. It gives both conjectures for all orders $3p$ and $4p$, $p$ odd prime, as well as restrictions at higher cofactors. A sign change turns a pair of opposite cosets into one row of distinct field entries. The original zero sum from the empty subset becomes a marked sum with a unique representation. The number of choices in the row can now vary while the prescribed projected sum is kept fixed.

For a free $m$-set in $C_2^q\times F$ with $F$ a finite field of odd order, the polynomial argument proves the following inequalities for every nonnegative integer $\ell$.
$$
2\ell m-2^q\ell^2\le 2|F|-2 .
$$
This includes a choice of signs before projecting by characters. That choice compensates for the positions with zero field coordinate. For general quotients one also needs a bound on the loss from the constraints on the counts. Sections 5–8 of [projection.md](projection.md) prove the bounds used in [projection.py](projection.py). The arbitrary-quotient estimates are paper arguments.

The paper extension in [involutions.md](involutions.md) settles both questions for $C_2^3$ times any odd-order field, including square orders of the field. In arbitrary binary rank it proves the strict square inequality for free sets containing an involution. It treats some cases without involutions by changing the signs in selected rows and comparing two different characters.

[projection.json](projection.json) lists every type at orders 324 through 4,557. Its target is $k=d_0(n)+1$ except at **odd** $n=25T_s$ in a **noncyclic** group, where $k=d_0(n)$. We ask for an exclusion at size $k$, including when the comparison with $C_n$ alone would be automatic. Each nonempty reason gives a sufficient test. An empty reason leaves the type for the descent. The projection tests cover 3,473 group types and every type at 2,329 orders.

| Reason | Meaning | Group types |
|---|---|---:|
| `generators` | Prime-power bound on coordinate generators | 163 |
| `field` | Odd elementary abelian group | 563 |
| `binary-field` | One binary factor and an odd elementary abelian group | 318 |
| `cover` | Hamming ball bound in Section 3 | 93 |
| `balance` | Opposite signs at paired binary coordinates | 10 |
| `switch` | Simultaneous comparison of two characters | 12 |
| `parity` | Integer slope for an elementary binary group times an odd field | 337 |
| `prime` | Order-$p$ subgroup test with its recorded prime and slope | 1,977 |
| Empty | No exclusion by this table | 5,848 |

[audit_projection.py](audit_projection.py) imports none of the other scripts. It reconstructs all groups, verifies the cyclic witnesses and recomputes the inequalities. It also rejects six altered tables or rows, checks 2,630 signed rows in both parities, checks 240 discrepancy bounds and the sign changes by independent row enumeration, and maximizes the actual projected score by dynamic programming on small quotients. This tests 135,781 profiles and 1,388,635 attainable targets at seven slopes in Section 7, and 620,402 profiles and 4,645,565 attainable targets in Section 8. Those small tests are independent checks of the estimates. The general statements rely on the proofs.


## 4. How the effective cutoff enters

The [large-order proof](effective.md) establishes two estimates for a free set of size $k\ge96$. Its support including the empty sum has size at least $\lfloor k^2/2\rfloor+2$. In an odd-order group we additionally have $n\ge T_k-1$, except possibly in a cyclic group at $k=5s+2$, $n=25T_s$. These are sufficient for the two conjectures by Section 1. For $k\le95$ and $n\ge4559$ we have $T_k\le n+1$ and $k^2<2n$. The remaining endpoint $n=4558$ is even, so the strict square inequality suffices.

The argument repeatedly removes a term that maximizes the loss of subset sums. If these losses stay large their sum contradicts the support budget. At a step of small loss, the autocorrelation of a set of subset sums has large first and second moments relative to what is possible without a large Fourier coefficient. Lifting in a maximizing character and counting the resulting sumsets a second time gives a short progression of cosets. Representing each point of a long interval of fibres twice constrains how the deleted terms can be restored. Once all terms are back, a count of the missing slots at low heights forces the exceptional kernel of order five or a contradiction.

The paper calculation includes an exhaustive input on groups through order 128, 1,001 initial lower bounds, rational certificates for 313 Fourier estimates and 870 interval tests, each over all feasible kernel orders. It ends at size 999, followed by the infinite continuation in Section 8 of [effective.md](effective.md). The [Lean derivation](formal.md) reaches the same conclusion from size 96 using different parameters and lower bounds. It uses the finite theorem only for kernels of order through 63. In particular `Threshold.from_96` in [SharpProof.lean](SharpProof.lean) can replace the entire separate large-set computation. Both approaches allow exactly the cyclic exception of Section 1 in the odd-order alternative.

### From 4,558 to 324

[The fixed-order argument](descent.md) works throughout a deletion chain with the exact group order and an upper bound on the exponent. This permits separate tests for each possible period, a search among the divisors for the possible costs of a character lift, and a loss bound even for a short lift whose heights do not wrap around the circle. The first and second moments are evaluated discretely. The proof uses a bound on the number of sums of two or more directions in an integer lift, proved in Section 6 there.

The separate arithmetic check of [descent.json.gz](descent.json.gz) verifies 1,882 unconditional and 51 conditional claims. It follows 19,237 chains with 187,149 steps and verifies 15,483 interval tests. The conditional claims use the [first few deletions](cubes.md) only for the groups given in [cubes.jsonl](cubes.jsonl). For each of these generating sets without involutions we certify an order of four terms, and sometimes a fifth, whose subset sums together with their translate by the total sum cover sufficiently many points. This forces a drop in the remaining support by complementation. The proof does not require independence of those sums outside this initial segment.

With the extra tests the descent gives exclusions for 6,488 types at 1,905 orders. The disjoint totals for all 9,321 types in this interval are

| First successful test | Group types |
|---|---:|
| Projection and related bounds | 3,473 |
| Descent without an extra hypothesis | 5,737 |
| Descent with an initial selection of four or five terms | 111 |

The 111 jobs have required bounds $32,49,52,54$ with respective multiplicities $57,24,25,5$. The 57 jobs at 32 require only four terms. A successful job applies to its specified group, even if the numerical descent also permits another group of the same exponent. This distinction is necessary in counting the exclusions.

### Combining the ranges

[Inventory](inventory.py) enumerates the group types independently and checks that the exclusion used for each type is at least as strong as required. It finds 643 types through 323 and 9,321 more through 4,557. There are 21 strict noncyclic exclusions, at orders $25,75,375,525,1125,1375,2275,2625,3825,4275$. Ten changes to the joins, including a weakened strict case and an incorrect square cutoff, are rejected. The individual exclusions rely on the proofs and replays above.

To see the conclusion explicitly, let $A$ be free of size $k$. For $n\le4557$ the exclusions imply $k\le d_0(n)$ and give $k<d_0(n)$ in the specified strict cases. For $n\ge4558$ the strict square inequality gives $k\le t$. Only the case $k=t$ in an odd-order group with $T_t>n+1$ needs further attention. Then $t\ge96$, so the odd-order estimate forces the group to be cyclic with $t=5s+2$ and $n=25T_s$. Thus the same conclusions hold for these orders.

In particular the witnesses in Section 1 give
\[
 \mathrm{Ol}(C_n)=d_0(n)+1,\qquad
 \mathrm{Ol}(G)\le\mathrm{Ol}(C_n),\qquad
 |A|<\sqrt{2n}.
\]
The middle inequality is strict for the noncyclic groups of odd order $25T_s$.

## 5. What Lean checks

The [Lean 4.36.0 log](lean.log) contains 2,274 theorem reports across 530 proof modules using `FormalConjecturesUtil`. The checkpoint combines 284 unchanged files from a clean 314-module build with 246 individual compilations. Each saved report was checked against the corresponding source digest and declaration list. The later full rebuild was interrupted at checkpoint time. A clean build of the complete current dependency graph remains a review step. The exact upstream revision is `007eaf78b9782af4e1ad81bdf5b5bdc978b23422` and the mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The upstream file and the supplied [original.lean](original.lean) have SHA-256 `0ef38625ec8948acb46e6c7441fb13844b3ed69d0206944ef8bb317c9811078f`. Its two open targets and the old [diagnostic probe](lean_probe.lean) are outside the proof build.

| Module | Verified statements |
|---|---|
| [Partial.lean](Partial.lean) | Specification API, weighted and indexed group algebra bounds, prime-power families, interval, even-order and shifted cyclic lower bounds |
| [Reduction.lean](Reduction.lean) | Five-lift cyclic lower bound for all parameters, sufficient numerical alternatives, reductions for a single excluded size and for the large-order cutoff |
| [Support.lean](Support.lean) | Unique-zero sumset inequality, symmetry under sign changes, unique representations, insertion recurrence and the pruning implication |
| [Augment.lean](Augment.lean) | Adjoining the negative total to the complementary set, a two-point overlap bound and the stronger pruning test when this element is outside the complement |
| [History.lean](History.lean) | Translates by earlier subset sums, their boundary costs, and the overlap correction used in the finite descent |
| [Height.lean](Height.lean) | Fibre size, counting integer layers and retaining a lower bound for total height after a deletion |
| [Cover.lean](Cover.lean) | Mixed-prime counting bound and both conjectures for $C_2^r\times C_3$ with $r\ge4$ |
| [Capacity.lean](Capacity.lean) | Cheapest positions, remainder term, numerical conditions for saturation and restoration under specified interval hypotheses |
| [Deletion.lean](Deletion.lean) | Proper supports, the loss under deletion, translation boundaries, counting by ordered pairs and the word length inequality |
| [Grid.lean](Grid.lean) | Degree lower bound for a polynomial with a single nonzero grid point |
| [SignedGrid.lean](SignedGrid.lean) | Triangular grid, collision factors and decoding a signed permutation |
| [PolynomialBound.lean](PolynomialBound.lean) | Two signed rows, including an optional restriction to even choices in one of them |
| [FieldOlson.lean](FieldOlson.lean) | Triangular lower bound on field sums and both assertions for an odd-order field, with an optional factor of order two |
| [Transfer.lean](Transfer.lean) | Transfer by additive equivalence, groups killed by an odd prime and their products with $C_2$, orders $p$ and $2p$ |
| [GridShift.lean](GridShift.lean) | Grid shift with unchanged highest-degree part |
| [OrdinaryGrid.lean](OrdinaryGrid.lean) | Marked restricted sums over fields and ordinary Vandermonde factors |
| [Restricted.lean](Restricted.lean) | The Dias da Silva–Hamidoune theorem for prime cyclic groups |
| [ProjectedRow.lean](ProjectedRow.lean) | Combining a kernel row with one oriented pair of rows |
| [Triple.lean](Triple.lean) | Both targets and the triangular bound at order $3p$ with $p$ odd prime |
| [ManyRows.lean](ManyRows.lean) | Joint signed grid on an arbitrary finite family of rows |
| [RowCost.lean](RowCost.lean) | The cost of a given set of rows in a parity polynomial and its integer lower bound |
| [SignBalance.lean](SignBalance.lean) | A sign character with prescribed values on a free binary set and a bound on the number of charged rows |
| [ParityGrid.lean](ParityGrid.lean) | Character projection onto selections admitting a binary correction |
| [ParityOlson.lean](ParityOlson.lean) | All integer slopes for an elementary binary group times an odd-order field |
| [SmallParity.lean](SmallParity.lean) | Both assertions for $C_2^2$ times any odd-order field and $C_2^3$ times any such field of nonsquare order |
| [OddInterpolation.lean](OddInterpolation.lean) | Polynomial interpolation on sums in the opposite parity |
| [EvenFibres.lean](EvenFibres.lean) | Alternative bounds for both fibres above the even residues modulo four |
| [FourthSquare.lean](FourthSquare.lean) | Rounding counts modulo four or two, including the prime three |
| [KernelCount.lean](KernelCount.lean) | Combining a support in a specified fibre with an ordinary restricted sumset |
| [Fourth.lean](Fourth.lean) | Both assertions for $C_4\times C_p$ and $C_{4p}$ at every odd prime $p$ |
| [Residual.lean](Residual.lean) | Choice of a binary character after removing paired labels in rank three |
| [RankThree.lean](RankThree.lean) | Hamming bound in the remaining square-order case and both assertions for $C_2^3$ times any field of odd order |
| [Split.lean](Split.lean) | Splitting off a prime of multiplicity one and proving both statements from the order assumption $\lvert G\rvert=4p$ alone |
| [Cube.lean](Cube.lean) | Initial deletion bound using the two translates of a prefix support |
| [Moment.lean](Moment.lean) | Truncated squares and a variance estimate uniform in the unknown density |
| [Autocorrelation.lean](Autocorrelation.lean) | Character orthogonality, exact second and fourth moments, and the discrete variance inequality |
| [Spectrum.lean](Spectrum.lean) | A nontrivial character of large modulus and the sine bound from translation |
| [Slack.lean](Slack.lean) | Replacing the actual size and loss with upper budgets in the moment estimates |
| [Layers.lean](Layers.lean) | Summation by parts for cumulative word counts and the two discrete moment bounds |
| [Word.lean](Word.lean) | The lower bound on loss from the word counts on one linear piece |
| [Step.lean](Step.lean) | Rounded lower bounds uniform in the unknown smaller-side size |
| [Atom.lean](Atom.lean) | Translates, exteriors and intersections of smallest sets of minimal expansion |
| [Cosets.lean](Cosets.lean) | The subgroup argument for the three cosets and the expansion of the word balls |
| [Directions.lean](Directions.lean) | Signed word counts from the involution and subgroup capacities |
| [OneStep.lean](OneStep.lean) | One erasure with the rounded loss bound in the ordinary deletion process |
| [Protect.lean](Protect.lean) | Involution support cost, protected gain and exact doubling on leaving a subgroup |
| [Ambient.lean](Ambient.lean) | Restriction to a subgroup, the half-order bound, strict growth and the four sums of a pair |
| [Schedule.lean](Schedule.lean) | The full induction for the initial support recurrence, conditional on the small profiles and numerical inequalities |
| [Sine.lean](Sine.lean) | Exact lower estimates of orders one and seven for the sine of the phase |
| [Phase.lean](Phase.lean) | The residue homomorphism for a finite character and its signed representatives |
| [Pairs.lean](Pairs.lean) | Vertical period and cyclic quotient from a subgroup of the product with the integers |
| [Normalize.lean](Normalize.lean) | Primitive integer heights, period divisibility, kernel size and normalization of the character |
| [LiftWords.lean](LiftWords.lean) | Injective projection of short words from the normalized lift |
| [Signal.lean](Signal.lean) | Derivation of the short-word and height bounds from a large Fourier coefficient |
| [Bridge.lean](Bridge.lean) | Exact upstream conclusions through order seven and conditional on the finite and large-order exclusions |
| [LiftCount.lean](LiftCount.lean) | Counting lifts of a word in the presence of many switches |
| [Interval.lean](Interval.lean) | Appending and reflecting a doubly represented interval and the gap forced by a unique sum |
| [Restore.lean](Restore.lean) | The support cost and disjoint-interval step in a cyclic quotient |
| [Stage.lean](Stage.lean) | Cost of packing the nonzero heights and the uniform width inequality (21) |
| [Recover.lean](Recover.lean) | Restoration along the full chain under (22) and the support consequence of the final width |
| [Fill.lean](Fill.lean) | Single coverage at the ends and double coverage after reducing equal residues |
| [Endpoints.lean](Endpoints.lean) | Final weight and support bounds from each of the three terminal intervals |
| [Extend.lean](Extend.lean) | Coverage at a meeting point, adding a kernel shift, and the two terms of height one |
| [Level.lean](Level.lean) | All strict internal choices of a fixed size in a full row over a prime kernel |
| [Seed.lean](Seed.lean) | Double coverage from the first four consecutive heights for a trivial kernel |
| [Omissions.lean](Omissions.lean) | The exact cost of omitted slots and of terms above the last packed height |
| [Occupied.lean](Occupied.lean) | Equality in packing forces every occupied level to contain a full fibre |
| [RowSum.lean](RowSum.lean) | Sum of whole rows with odd kernel order and the cyclicity test for a prime kernel |
| [Exceptional.lean](Exceptional.lean) | Equality and double coverage of the interior force cyclicity for a prime odd kernel |
| [Formula.lean](Formula.lean) | Exact arithmetic for the candidate cyclic formula and its unconditional lower bound |
| [Profile.lean](Profile.lean) | Reduction to one exclusion per type including the strengthened exceptional case |
| [Warm.lean](Warm.lean) | Initial loss bound and the starting potential without a finite base table |
| [Rough.lean](Rough.lean) | Universal bound $16M\ge m^2+2$ by descent to a proper subgroup |
| [Rate.lean](Rate.lean) | A closed lower estimate for the loss when the smaller side is large |
| [Relief.lean](Relief.lean) | Bounding involutions and subgroup sizes to obtain loss at least $c-10s$ |
| [Delay.lean](Delay.lean) | The first $3s$ steps and the transition to a smaller group |
| [Uniform.lean](Uniform.lean) | Unconditional inequality $(m-14s)_+^2\le 2M$ whenever $m\le s^2$ and $s\ge1$ |
| [Leading.lean](Leading.lean) | Both conclusions up to a factor $1+1/t$ as soon as $n\ge(30t+1)^4$ |
| [Mask.lean](Mask.lean) | Pointwise verification of the bit operations for signed subset sums |
| [Traverse.lean](Traverse.lean) | Completeness of the signed search on labelled groups |
| [Radix.lean](Radix.lean) | Labels and mixed-radix subtraction for a group of arbitrary finite order |
| [Factors.lean](Factors.lean) | Enumeration of elementary divisors and soundness of the group test at a given order |
| [SmallOrder.lean](SmallOrder.lean) | One-factor cyclicity and the stronger exclusion for the noncyclic type at order 25 |
| [Eighteen.lean](Eighteen.lean) | Kernel reduction of the finite searches for orders 6 through 18 |
| [TwentyFour.lean](TwentyFour.lean) | Kernel reduction for orders 19 through 24 |
| [TwentySeven.lean](TwentySeven.lean) | Kernel reduction for orders 25 through 27 |
| [ThirtyOne.lean](ThirtyOne.lean) | Kernel reduction for orders 28 through 31 |
| [Initial.lean](Initial.lean) | Both exact statements and the stronger cyclic conclusions through order 31 |
| [Spread.lean](Spread.lean) | Correctness of the repeated bit masks in the packed search |
| [Panel.lean](Panel.lean) | Subset states and size masks in the parallel computation |
| [Block.lean](Block.lean) | The block representing any prescribed subset of the initial directions |
| [Sweep.lean](Sweep.lean) | Completeness of the search in the remaining directions |
| [Packed.lean](Packed.lean) | End-to-end reduction of a labelled group exclusion to a packed search |
| [AllTwo.lean](AllTwo.lean) | Short exclusion when every element is its own inverse |
| [CheckAll.lean](CheckAll.lean) | Applying the packed verification to all types of an order |
| [Shortcuts.lean](Shortcuts.lean) | Deducing the exact targets from the prime and square bounds near order 40 |
| [Batch32.lean](Batch32.lean) | Packed kernel check for every group of order 32 |
| [Batch33.lean](Batch33.lean) | Packed kernel check for every group of order 33 |
| [Batch35.lean](Batch35.lean) | Packed kernel check for every group of order 35 |
| [Batch36.lean](Batch36.lean) | Packed kernel check for every group of order 36 |
| [Batch40.lean](Batch40.lean) | Packed kernel check for every group of order 40 |
| [Batch42.lean](Batch42.lean) | Packed kernel check for every group of order 42 |
| [Batch45.lean](Batch45.lean) | Packed kernel check for every group of order 45 |
| [FiniteCut.lean](FiniteCut.lean) | The two conjectures, the cyclic formula and the strict exceptional comparison through order 47 |
| [Conclusion.lean](Conclusion.lean) | Both exact statements and the stronger cyclic formula conditional on three inputs above order 47 |
| [Launch.lean](Launch.lean) | The three linear bounds on cumulative loss after the first exponential increase |
| [Accelerate.lean](Accelerate.lean) | Derivation of the required increments from the two one-step inequalities |
| [Guard.lean](Guard.lean) | Involutions, small subgroups and preservation of generation for set sizes above three quarters of the starting size |
| [Prune.lean](Prune.lean) | Deletion to the first stopping point with guaranteed cumulative loss |
| [StopPoint.lean](StopPoint.lean) | A simultaneous upper bound on the boundary in every signed direction |
| [Window.lean](Window.lean) | Finding a set and a side of the support with all the numerical hypotheses of the infinite Fourier step |
| [Orient.lean](Orient.lean) | Choosing signs and a restoration path, including uniqueness and injectivity |
| [EndFacts.lean](EndFacts.lean) | Sharp numerical consequences for every saturated kernel size |
| [Saturated.lean](Saturated.lean) | Covers and the exceptional case at a kernel of order five |
| [Settlement.lean](Settlement.lean) | The two estimates from saturated endpoints |
| [Headroom.lean](Headroom.lean) | Bounds on the number of terms of height zero from the two small profiles |
| [Geometry.lean](Geometry.lean) | Precise local hypotheses for progressions, interval seeds, and endpoints |
| [Fee.lean](Fee.lean) | Uniform allowance and terminal exclusion of kernels of order at least thirty |
| [ReturnPath.lean](ReturnPath.lean) | Restoring every term and deriving the estimates in the generated group given the local inputs |
| [Infinite.lean](Infinite.lean) | Strong induction beyond size 999 and both conclusions given the stated finite and geometric inputs |
| [Deficit.lean](Deficit.lean) | Packing deficits for the two critical cases |
| [Reference.lean](Reference.lean) | Reference height and exact excess over cheapest packing |
| [Expense.lean](Expense.lean) | Two bounds on the number of missing low positions |
| [Bands.lean](Bands.lean) | Counts on consecutive ranges of heights |
| [Collisions.lean](Collisions.lean) | Two representations obtained by intersecting disjoint bands after reflection |
| [Crossing.lean](Crossing.lean) | Starting an interval in the presence of at most nine missing positions |
| [BandSize.lean](BandSize.lean) | Uniform choices of the intervals and auxiliary heights |
| [Ordered.lean](Ordered.lean) | Inserting terms in increasing order of height |
| [Refinement.lean](Refinement.lean) | Producing the smaller interval endpoint after restoration |
| [FullRows.lean](FullRows.lean) | Deducing complete low rows, a saturated kernel and the eight possible kernel sizes |
| [Mirror.lean](Mirror.lean) | Full support at half the group order in the even and larger odd cases |
| [ZeroHeight.lean](ZeroHeight.lean) | Filling the zero fibre with the kernel terms |
| [LastWidth.lean](LastWidth.lean) | Width estimates for extension from the complete rows |
| [RowSeeds.lean](RowSeeds.lean) | The three initial choices from the full rows |
| [Terminal.lean](Terminal.lean) | The terminal implication with a common row argument from size 500 |
| [Middle.lean](Middle.lean) | Extending a seed through a reserve and then all unused terms |
| [Rectangle.lean](Rectangle.lean) | Density and total weight in an oriented rectangle |
| [OffDiagonal.lean](OffDiagonal.lean) | Turning ordered complementary pairs into two different subsets |
| [BlockCover.lean](BlockCover.lean) | Double coverage from one block with enough occupied positions |
| [Reserve.lean](Reserve.lean) | A light initial segment extending the width up to the largest height |
| [Halves.lean](Halves.lean) | Cutting a row interval at the first sufficient surplus |
| [Tall.lean](Tall.lean) | The lighter of two disjoint blocks gives a seed in tall rectangles |
| [Starters.lean](Starters.lean) | Averaging over the first term gives two triples in a dense level |
| [Distances.lean](Distances.lean) | Finding prescribed height differences and a crowded row |
| [Choices.lean](Choices.lean) | Pair choices that enlarge a covered interval |
| [FourChoices.lean](FourChoices.lean) | Choosing one term from each pair to extend the starting interval |
| [Intermediate.lean](Intermediate.lean) | Validating the endpoints for three to ten levels |
| [KernelChoice.lean](KernelChoice.lean) | A kernel difference that nearly doubles small sets of attainable sums |
| [Attained.lean](Attained.lean) | Tracking attainable sums in one unreduced fibre |
| [Deficiency.lean](Deficiency.lean) | Iterating the quadratic estimate for the number of missing sums |
| [SameLevel.lean](SameLevel.lean) | Filling one fibre by choices at a common height |
| [Shallow.lean](Shallow.lean) | Obtaining a doubly covered interval when there are one or two positive heights |
| [AllSeeds.lean](AllSeeds.lean) | Unconditional interval seeds from set size 720 and the remaining induction inputs |
| [Cylinder.lean](Cylinder.lean) | Counting cosets modulo a vector of positive height |
| [DoubleLifts.lean](DoubleLifts.lean) | Separating the two possible preimages after projection |
| [MixedWords.lean](MixedWords.lean) | Elementary expansion and the sum over switched letters |
| [LiftSlope.lean](LiftSlope.lean) | A linear lower bound at every radius from the first four radii |
| [Rolled.lean](Rolled.lean) | Counting words in a band that generates the whole group of lifts |
| [AxesGroup.lean](AxesGroup.lean) | Working inside the subgroup generated by the lifted directions |
| [AxisSigns.lean](AxisSigns.lean) | Fixing the signs and attaining the largest height |
| [AxisGrowth.lean](AxisGrowth.lean) | Switching gives the growth bound for short words back in the original group |
| [Radius.lean](Radius.lean) | Progression or expansion at any radius permitted by a Fourier coefficient |
| [LayerSums.lean](LayerSums.lean) | Exact finite sums of the two overlap weights |
| [Mass.lean](Mass.lean) | Converting linear expansion into nominal multiplicities |
| [FourierTests.lean](FourierTests.lean) | The two numerical tests needed to improve or finish a growth bound |
| [TwoRanges.lean](TwoRanges.lean) | One parameter choice below density 0.29 and one above it |
| [Progressions.lean](Progressions.lean) | At most three applications of the moment estimate force a short progression |
| [SmallValues.lean](SmallValues.lean) | Unconditional bounds on the number of terms in a progression kernel |
| [FiniteInputs.lean](FiniteInputs.lean) | The exact statements from the two remaining ranges of orders |
| [Tariff.lean](Tariff.lean) | An integral deletion bound using only the first ball |
| [Ledger.lean](Ledger.lean) | A recurrence for proving a uniform quadratic bound for all support sizes |
| [Ramp.lean](Ramp.lean) | A closed estimate for the deletion recurrence from size 160 onwards |
| [FifthSchedule.lean](FifthSchedule.lean) | An unconditional schedule for a fifth of the square |
| [FifthSupport.lean](FifthSupport.lean) | Every free set of size m has at least m²/5 subset sums |
| [Buffer.lean](Buffer.lean) | A quadratic support bound with an absolute error term |
| [Cutover.lean](Cutover.lean) | Converting a support bound into an explicit order cutoff |
| [LargeOrder.lean](LargeOrder.lean) | Both questions, the cyclic formula and strict comparison above a concrete cutoff |
| [LongRate.lean](LongRate.lean) | An integral loss using many radii of the signed directions |
| [RangeStep.lean](RangeStep.lean) | Combining the two loss estimates at each deletion |
| [RangeCheck.lean](RangeCheck.lean) | The finite support calculation within a single range |
| [RangeExtend.lean](RangeExtend.lean) | Applying a calculation at the lower end of a range to all its sizes |
| [RangeData.lean](RangeData.lean) | Kernel verification in 24 ranges of set sizes through 999 |
| [Border.lean](Border.lean) | A uniform margin at every size from 750 on |
| [Hold.lean](Hold.lean) | Retention of generation with a uniform lower bound |
| [Rescale.lean](Rescale.lean) | Using the moment argument at the size of the remaining set |
| [EarlyCharge.lean](EarlyCharge.lean) | The central interval cost for sets with at least 500 terms |
| [Anchors.lean](Anchors.lean) | Six more support checks between sizes 500 and 749 |
| [WholeInterval.lean](WholeInterval.lean) | Using the central interval without restoring deleted terms |
| [DownTo.lean](DownTo.lean) | The descent cannot reach size 500 within the available support budget |
| [SizeCut.lean](SizeCut.lean) | Passing from generating sets to all groups and from sizes to orders |
| [Reach.lean](Reach.lean) | The sharp support and odd order alternatives from size 1,000 |
| [Coarse.lean](Coarse.lean) | A support bound of three tenths of the square from size 200 |
| [Opening.lean](Opening.lean) | Checking the first 39 deletion costs at sizes 500 through 999 |
| [Itinerary.lean](Itinerary.lean) | A restoration path retaining the support budget at each size |
| [FirstLeg.lean](FirstLeg.lean) | Preserving generation and tracking individual losses in the first 39 deletions |
| [SecondLeg.lean](SecondLeg.lean) | The support reserve forces a stopping set above size 200 |
| [Shape.lean](Shape.lean) | Common geometric data needed for the Fourier tests |
| [QuietSide.lean](QuietSide.lean) | Extracting a thick side and large balls at a shorter stop |
| [ShortStop.lean](ShortStop.lean) | A short progression reached with the support bounds recorded |
| [Allowances.lean](Allowances.lean) | Endpoint inequalities for the three possible progression heights |
| [Travel.lean](Travel.lean) | Room at every restoration from size 200 |
| [KernelCost.lean](KernelCost.lean) | Eliminating kernel orders at least 27 in the endpoint comparison |
| [Admissible.lean](Admissible.lean) | The two endpoint criteria give a common small-kernel bound |
| [LocalSeed.lean](LocalSeed.lean) | A central interval with a controlled cost at every size from 200 to 999 |
| [ShortReach.lean](ShortReach.lean) | The sharp estimates from size 500 and both conclusions at orders from 124,749 |
| [Trapezoid.lean](Trapezoid.lean) | A sharper estimate for the discrete sum of squared overlaps |
| [VariableRate.lean](VariableRate.lean) | Two overlap tests at a variable rate |
| [Improve.lean](Improve.lean) | Improving the radius with a variable expansion rate |
| [Baseline.lean](Baseline.lean) | An explicit support curve from size 80 to size 219 |
| [SplitRate.lean](SplitRate.lean) | Splitting the overlap estimate according to density |
| [Rate1020.lean](Rate1020.lean) | A progression from loss at most 1.02 times the set size |
| [Rate1100.lean](Rate1100.lean) | A progression from loss at most 1.1 times the set size |
| [Rate1155.lean](Rate1155.lean) | A progression from loss at most 1.155 times the set size |
| [Rate1200.lean](Rate1200.lean) | A progression from loss at most 1.2 times the set size |
| [Rate1225.lean](Rate1225.lean) | A progression from loss at most 1.225 times the set size |
| [FasterBalls.lean](FasterBalls.lean) | A uniform lower bound on the sizes of balls from set size 80 |
| [Pace.lean](Pace.lean) | Choosing one of five Fourier estimates or using ordinary deletion |
| [Flexible.lean](Flexible.lean) | Applying the variable estimates in a finite descent |
| [Landings.lean](Landings.lean) | Kernel checks of the deletion test from size 250 to size 499 |
| [SparePairs.lean](SparePairs.lean) | Bounding the total omissions in two disjoint intervals |
| [BandPlan.lean](BandPlan.lean) | A smaller choice of bands for kernel sizes through 23 |
| [Sliced.lean](Sliced.lean) | Using the paired bands to cover the full middle of the interval |
| [Depth.lean](Depth.lean) | A common depth and at most ten omitted slots |
| [TripleSpace.lean](TripleSpace.lean) | A first row at height one suffices for larger kernels |
| [Triples.lean](Triples.lean) | Building and extending the covered fibre of height three |
| [Narrower.lean](Narrower.lean) | A smaller endpoint either forces saturation or excludes the kernel |
| [Overhead.lean](Overhead.lean) | Accounting for the kernel terms in the upper bound on excess weight |
| [RevisedEnd.lean](RevisedEnd.lean) | The endpoint argument for set sizes from 300 to 499 |
| [Terrain.lean](Terrain.lean) | Finite arithmetic for the three ways of starting an interval |
| [Columns.lean](Columns.lean) | Checking all positive parameters with product at most 649 |
| [BackCost.lean](BackCost.lean) | Checking the endpoint at the smallest possible size |
| [Strip.lean](Strip.lean) | The data common to the geometric constructions |
| [Blocks.lean](Blocks.lean) | Using the verified surplus to start with two height blocks |
| [SlotReserve.lean](SlotReserve.lean) | Finding a reserve inside a specified height interval |
| [RowPairing.lean](RowPairing.lean) | Combining a dense row with pairs of prescribed height differences |
| [PairSeeds.lean](PairSeeds.lean) | Adding the reserved terms after two or three pairs |
| [StartingFibre.lean](StartingFibre.lean) | Starting with the kernel terms at height zero |
| [EqualPairs.lean](EqualPairs.lean) | Running the same-height choices with an exact deficiency bound |
| [LevelSeed.lean](LevelSeed.lean) | Extending the first covered fibre through three levels |
| [Layout.lean](Layout.lean) | Covering the interval with a cost valid under restoration |
| [RouteEnd.lean](RouteEnd.lean) | Restoring a progression obtained by the finite descent |
| [Closer.lean](Closer.lean) | The sharp estimates from size 300 and both conclusions from order 44,849 |
| [Price.lean](Price.lean) | Repeated tightening of the endpoint at a fixed lower bound on the size |
| [LastTest.lean](LastTest.lean) | Complete initial rows from the final excess bound |
| [FlexibleCuts.lean](FlexibleCuts.lean) | Moving a verified pair of height intervals to a larger set size |
| [PairTighten.lean](PairTighten.lean) | Tightening with two disjoint bands and a variable omission count |
| [TripleTighten.lean](TripleTighten.lean) | Starting at height three with the actual number of missing positions |
| [RefineEnd.lean](RefineEnd.lean) | Soundness of any finite sequence of endpoint improvements |
| [Fifteen.lean](Fifteen.lean) | A short support computation at size fifteen |
| [TwoLargest.lean](TwoLargest.lean) | Selecting two different heights with a large combined count |
| [Crossed.lean](Crossed.lean) | Two representations using terms from different heights |
| [Sixteen.lean](Sixteen.lean) | An improved bound on the height-zero set for kernel orders through 57 |
| [PackTests.lean](PackTests.lean) | Numerical alternatives for intervals with at least eighty terms |
| [CheckingPacks.lean](CheckingPacks.lean) | All positive parameters with product through 389 |
| [WideSeeds.lean](WideSeeds.lean) | Combining two heights with width choices and a reserve |
| [GroundChoice.lean](GroundChoice.lean) | Checking each possible number of kernel terms for the shallow strips |
| [ChooseBand.lean](ChooseBand.lean) | A common conclusion for all the choices of heights |
| [PackSeed.lean](PackSeed.lean) | Interpreting the numerical tests as covers in the group |
| [PaidRoute.lean](PaidRoute.lean) | Returning from a smaller strip with a verified endpoint |
| [Near.lean](Near.lean) | The estimates from size 250 and both conclusions from order 31,124 |
| [Ceiling.lean](Ceiling.lean) | Integer implementation of the word length loss |
| [TrialCurve.lean](TrialCurve.lean) | An integer schedule through set size 250 |
| [TrialRun.lean](TrialRun.lean) | Kernel evaluation of the 249 support schedules |
| [Curb.lean](Curb.lean) | Justifying the small-subgroup and ordinary deletion entries |
| [CurveLower.lean](CurveLower.lean) | An unconditional support bound obtained by induction through size 250 |
| [Acceleration.lean](Acceleration.lean) | Combining deletion charges with estimates from the overlap function |
| [Excursion.lean](Excursion.lean) | Restoration paths from checked deletion schedules |
| [BySteps.lean](BySteps.lean) | Reaching a progression with at least eighty terms for sizes 225 through 249 |
| [Reduced.lean](Reduced.lean) | The sharp estimates from size 225 and both conclusions from order 25,199 |
| [MorePairs.lean](MorePairs.lean) | Disjoint pairs in a height band after earlier positions have been used |
| [Several.lean](Several.lean) | Sums of several disjoint pairs and a shorter endpoint |
| [ScaleRates.lean](ScaleRates.lean) | Clearing the denominators of the moment inequalities |
| [RateChain.lean](RateChain.lean) | Iterating the moment bound from integer witnesses |
| [DensityWindows.lean](DensityWindows.lean) | Checking all possible densities for a given boundary loss |
| [RatePremises.lean](RatePremises.lean) | The first step and the boundary estimate for the selected density interval |
| [FirstRates.lean](FirstRates.lean) | Eleven rates certified on six density intervals each |
| [SizeRates.lean](SizeRates.lean) | A certified rate table applied to signed directions |
| [Descent209.lean](Descent209.lean) | Six density ranges suffice to reach size 209 |
| [Further.lean](Further.lean) | The sharp estimates from size 209 and both conclusions from order 21,735 |
| [Thicken.lean](Thicken.lean) | Singles or consecutive pairs from a dense remainder |
| [Climb.lean](Climb.lean) | Reaching full width with a bounded number of pairs |
| [FullTests.lean](FullTests.lean) | Allowing the number of height-zero terms to affect the construction |
| [FullTable.lean](FullTable.lean) | Arithmetic for wider progressions through product 285 |
| [FurtherSlope.lean](FurtherSlope.lean) | A stronger slope when the quotient is larger |
| [NextRates.lean](NextRates.lean) | Moment certificates for the wider progression test |
| [BroadLift.lean](BroadLift.lean) | Expansion unless the directions fit within the factor eleven eighths |
| [Descent187.lean](Descent187.lean) | Descent to a wider progression for sizes 187 through 208 |
| [FullSeed.lean](FullSeed.lean) | An interval in every eligible wider progression |
| [Broader.lean](Broader.lean) | The sharp estimates from size 187 and both conclusions from order 17,390 |
| [TrimFibre.lean](TrimFibre.lean) | Covering a single fibre using a set of bounded weight |
| [Patterns.lean](Patterns.lean) | A height pattern with freely chosen positive differences |
| [PatternReserve.lean](PatternReserve.lean) | Paying for a prescribed sequence of height differences |
| [SplitRates.lean](SplitRates.lean) | Rates for the two ranges below size 187 |
| [Combined.lean](Combined.lean) | Height patterns for two progression bounds with at least 62 terms |
| [SplitTable.lean](SplitTable.lean) | The arithmetic for progressions with product through 255 |
| [Descent166.lean](Descent166.lean) | Changing rates and the stopping condition at size 80 |
| [SplitSeed.lean](SplitSeed.lean) | Using the support bounds inside the kernel and interpreting the height patterns |
| [SplitProof.lean](SplitProof.lean) | The sharp estimates from size 166 and both conclusions from order 13,694 |
| [SeparateCost.lean](SeparateCost.lean) | The weight paid for leaving slots vacant below a cut |
| [HoleCount.lean](HoleCount.lean) | A quadratic bound on the number of vacant low positions |
| [LongerSlope.lean](LongerSlope.lean) | Growth for the factor 57 over 40 |
| [LongerLift.lean](LongerLift.lean) | An expansion rate of 2.85 in the absence of the longer progression |
| [DoubleRates.lean](DoubleRates.lean) | Rate tables for the last two parts of a descent below size 166 |
| [Trail.lean](Trail.lean) | Restoration with a budget chosen separately at each size |
| [EarlyGrowth.lean](EarlyGrowth.lean) | Growth from the size of the directions and a peak on the smaller side |
| [TrailTest.lean](TrailTest.lean) | A variable restoration budget in the deletion schedule |
| [TallStops.lean](TallStops.lean) | The valid stopping conditions above sizes 51 and 79 |
| [Descent147.lean](Descent147.lean) | Variable restoration costs for starting sizes 147 through 165 |
| [Upgrade.lean](Upgrade.lean) | Using either the ordinary or the quadratic bound for a repair |
| [RegularTests.lean](RegularTests.lean) | Intervals with a general acceptance test and the budget 33 times the size |
| [RegularTable.lean](RegularTable.lean) | Verification for positive products through 235 |
| [Available.lean](Available.lean) | Obtaining an interval that passes the supplied numerical test |
| [LinearTrail.lean](LinearTrail.lean) | Restoring an interval with a linear allowance for its cost |
| [JointProof.lean](JointProof.lean) | The sharp estimates from size 147 and both conclusions from order 10,730 |
| [Renumber.lean](Renumber.lean) | Minimizing an ordered pair over checked changes of labels |
| [TileCounter.lean](TileCounter.lean) | Counting the set bits in every byte by three pairwise additions |
| [Population.lean](Population.lean) | A lower bound on set size from parallel byte counts |
| [Viable.lean](Viable.lean) | Discarding prefixes by support size and uniqueness |
| [RowSearch.lean](RowSearch.lean) | A recursive search retaining only viable neighbours |
| [PairCheck.lean](PairCheck.lean) | An exact exclusion test using a least pair of directions |
| [Orbit49.lean](Orbit49.lean) | Excluding size 10 for elementary divisors 49 |
| [Orbit7x7.lean](Orbit7x7.lean) | Excluding size 10 for elementary divisors 7, 7 |
| [Orbit3x16.lean](Orbit3x16.lean) | Excluding size 10 for elementary divisors 3, 16 |
| [Orbit3x4x4.lean](Orbit3x4x4.lean) | Excluding size 10 for elementary divisors 3, 4, 4 |
| [Orbit2x3x8.lean](Orbit2x3x8.lean) | Excluding size 10 for elementary divisors 2, 3, 8 |
| [Orbit2x2x3x4.lean](Orbit2x2x3x4.lean) | Excluding size 10 for elementary divisors 2, 2, 3, 4 in 3 segments |
| [Orbit2x5x5.lean](Orbit2x5x5.lean) | Excluding size 10 for elementary divisors 2, 5, 5 |
| [Orbit2x25.lean](Orbit2x25.lean) | Excluding size 10 for elementary divisors 2, 25 |
| [Orbit3x17.lean](Orbit3x17.lean) | Excluding size 10 for elementary divisors 3, 17 |
| [Orbit2x3x3x3.lean](Orbit2x3x3x3.lean) | Excluding size 11 for elementary divisors 2, 3, 3, 3 |
| [Orbit2x3x9.lean](Orbit2x3x9.lean) | Excluding size 11 for elementary divisors 2, 3, 9 |
| [Orbit2x27.lean](Orbit2x27.lean) | Excluding size 11 for elementary divisors 2, 27 |
| [Orbit5x11.lean](Orbit5x11.lean) | Excluding size 11 for elementary divisors 5, 11 |
| [LabelEquiv.lean](LabelEquiv.lean) | Transport between groups with the same elementary divisor labels |
| [LabelBounds.lean](LabelBounds.lean) | From single types to all groups, with two applications of the binary bounds |
| [Order49.lean](Order49.lean) | The exact target for all abelian groups of order 49 |
| [Third.lean](Third.lean) | Dividing a search according to the largest remaining label in a chosen order |
| [Segments.lean](Segments.lean) | Joining consecutive segments of the search |
| [ClosedChunks.lean](ClosedChunks.lean) | Joining successful checks without unfolding their Boolean calculations |
| [ChangeDigits.lean](ChangeDigits.lean) | Checking a new radix list by its action on labels |
| [Orbit7x8.lean](Orbit7x8.lean) | Excluding size 11 for elementary divisors 7, 8 in 2 segments |
| [Order48.lean](Order48.lean) | The exact target for all abelian groups of order 48 |
| [Orbit2x4x7.lean](Orbit2x4x7.lean) | Excluding size 11 for elementary divisors 2, 4, 7 in 2 segments |
| [Order50.lean](Order50.lean) | The exact target for all abelian groups of order 50 |
| [Order51.lean](Order51.lean) | The exact target for all abelian groups of order 51 |
| [Order54.lean](Order54.lean) | The exact target for all abelian groups of order 54 |
| [Order55.lean](Order55.lean) | The exact target for all abelian groups of order 55 |
| [Order56.lean](Order56.lean) | The exact target for all abelian groups of order 56 |
| [ExtendCut.lean](ExtendCut.lean) | Both statements and the cyclic formula through order 63 |
| [Orbit2x2x3x5.lean](Orbit2x2x3x5.lean) | Excluding size 11 for elementary divisors 2, 2, 3, 5 in 3 segments |
| [Orbit3x4x5.lean](Orbit3x4x5.lean) | Excluding size 11 for elementary divisors 3, 4, 5 in 4 segments |
| [Orbit3x3x7.lean](Orbit3x3x7.lean) | Excluding size 11 for elementary divisors 3, 3, 7 in 2 segments |
| [Orbit7x9.lean](Orbit7x9.lean) | Excluding size 11 for elementary divisors 7, 9 in 3 segments |
| [Order60.lean](Order60.lean) | The exact target for all abelian groups of order 60 |
| [Order63.lean](Order63.lean) | The exact target for all abelian groups of order 63 |
| [ThinDoubles.lean](ThinDoubles.lean) | When a small doubling constant forces three translates |
| [FirstLifts.lean](FirstLifts.lean) | Uniform lower bounds at radii two and three |
| [FourthLift.lean](FourthLift.lean) | A fourth word count and full-rate growth thereafter |
| [UniformSlope.lean](UniformSlope.lean) | A variable slope and intercept for the switched words |
| [UniformAxis.lean](UniformAxis.lean) | A variable slope from an axis of maximum height |
| [BroadResponse.lean](BroadResponse.lean) | Forcing a progression from a checked family of slopes |
| [ParityCost.lean](ParityCost.lean) | Using the parity of the kernel in the endpoint budget |
| [LastRows.lean](LastRows.lean) | The first full rows from the exact excess weight |
| [NextInterval.lean](NextInterval.lean) | Two sufficient conditions for a smaller endpoint |
| [Rebuild.lean](Rebuild.lean) | Repeated interval extension with the parity bound |
| [Matching.lean](Matching.lean) | Completing a partial matching with at most one unmatched point |
| [Exchange.lean](Exchange.lean) | The nonisolated vertices of a matching are interchangeable |
| [HitShare.lean](HitShare.lean) | Sharing a unit among the vertices of fully occupied edges |
| [MeanShare.lean](MeanShare.lean) | Counting the subsets which meet a prescribed matching |
| [PairPalette.lean](PairPalette.lean) | Counting distinct pair sums in a large subset |
| [PairSelection.lean](PairSelection.lean) | Keeping almost as many pair sums as there were elements |
| [InternalSums.lean](InternalSums.lean) | A uniform bound for every internal restricted sumset |
| [VariableWidth.lean](VariableWidth.lean) | Extending an interval when positions can vary inside a row |
| [GrowWidth.lean](GrowWidth.lean) | Finding either a short term or a pair which doubles the current width |
| [ExpandWidth.lean](ExpandWidth.lean) | Logarithmically many costly pairs suffice for a short strip |
| [JoinFibres.lean](JoinFibres.lean) | Double representation from attainable sums in two fibres |
| [RowRange.lean](RowRange.lean) | Attainable sets at each internal count in one row |
| [MovingRows.lean](MovingRows.lean) | Combining two rows with freely varying counts |
| [ShiftExtend.lean](ShiftExtend.lean) | Restoring unused positions as additional free shifts |
| [ShiftedSeed.lean](ShiftedSeed.lean) | Starting a symmetric interval with two variable families |
| [TwoMoving.lean](TwoMoving.lean) | Varying both counts in the two most populated rows |
| [OneMoving.lean](OneMoving.lean) | Varying one row after a bounded number of equal-height choices |
| [EarlyRun.lean](EarlyRun.lean) | Charging availability only before an equal-height choice |
| [SparsePair.lean](SparsePair.lean) | Two overlaps suffice for a prescribed height with no group constraint |
| [Adjacent.lean](Adjacent.lean) | Reducing the least selected height by at most one gap |
| [RadiusRun.lean](RadiusRun.lean) | Accumulating radii with a single final correction in the group |
| [Reserved.lean](Reserved.lean) | Shifting by all subsets up to a specified size |
| [HeadStart.lean](HeadStart.lean) | Lowering an endpoint by repeated use of disjoint pairs and shifts |
| [InitialChoice.lean](InitialChoice.lean) | Checking a proposed construction at one kernel population |
| [StripPlan.lean](StripPlan.lean) | A finite list of starting intervals and a repair after restoration |
| [ThinSeed.lean](ThinSeed.lean) | An interval from coincident pair sums in a strip of thickness one |
| [RoundedRows.lean](RoundedRows.lean) | Rounding the average to find two or three dense rows |
| [ThirdRow.lean](ThirdRow.lean) | Two choices in a third row when the first two fill a fibre |
| [CrossedAt.lean](CrossedAt.lean) | A specified pair of rows of sufficient total size |
| [ThreeHeights.lean](ThreeHeights.lean) | Bounding the weight of a choice using three rows |
| [RoundedSeed.lean](RoundedSeed.lean) | Using a third row only in the odd case |
| [RoundedPattern.lean](RoundedPattern.lean) | Prescribed differences after the refined thin or rounded start |
| [RoundedSeries.lean](RoundedSeries.lean) | An interval with a rounded start and a reserve of low terms |
| [TripleEdge.lean](TripleEdge.lean) | Reaching the third height on a single level |
| [PrefixCap.lean](PrefixCap.lean) | Using the verified finite range to limit the kernel size |
| [StripLimit.lean](StripLimit.lean) | The minimum size used for each possible rectangle area |
| [Columns1.lean](Columns1.lean) | Interval checks for kernel order 1 |
| [Columns2.lean](Columns2.lean) | Interval checks for kernel orders 2 to 3 |
| [Columns4.lean](Columns4.lean) | Interval checks for kernel orders 4 to 6 |
| [Columns7.lean](Columns7.lean) | Interval checks for kernel orders 7 to 11 |
| [Columns12.lean](Columns12.lean) | Interval checks for kernel orders 12 to 21 |
| [Columns22.lean](Columns22.lean) | Interval checks for kernel orders 22 to 38 |
| [Columns39.lean](Columns39.lean) | Interval checks for kernel orders 39 to 79 |
| [Columns80.lean](Columns80.lean) | Interval checks for kernel orders 80 to 146 |
| [Columns147.lean](Columns147.lean) | Interval checks for kernel orders 147 to 233 |
| [StripGrid.lean](StripGrid.lean) | All interval checks for products through 233 |
| [BinaryCosets.lean](BinaryCosets.lean) | Divisibility of support by the number of sums of the involutions |
| [KeepFixed.lean](KeepFixed.lean) | Bounding every directional boundary while retaining all involutions |
| [RateQuote.lean](RateQuote.lean) | Boundary gains from individually checked rate certificates |
| [Quotations0.lean](Quotations0.lean) | Rate certificates for entries 1 to 64 |
| [Quotations4.lean](Quotations4.lean) | Rate certificates for entries 65 to 128 |
| [Quotations8.lean](Quotations8.lean) | Rate certificates for entries 129 to 192 |
| [Quotations12.lean](Quotations12.lean) | Rate certificates for entries 193 to 256 |
| [Quotations16.lean](Quotations16.lean) | Rate certificates for entries 257 to 292 |
| [QuoteBook.lean](QuoteBook.lean) | Index of certified rates |
| [FirstStrip.lean](FirstStrip.lean) | An interval of cost at most sixteen times the remaining size |
| [RoomLeft.lean](RoomLeft.lean) | Tracking the cost still available for restoring deleted terms |
| [RestoreStrip.lean](RestoreStrip.lean) | Restore a strip or get a support bound below size ninety-six |
| [FixedBound.lean](FixedBound.lean) | Rounding lower bounds for sets with a specified number of involutions |
| [PriceStep.lean](PriceStep.lean) | Deleting a movable element with an optional higher bound on the loss |
| [FollowPath.lean](FollowPath.lean) | Checking a whole deletion path by induction on its list of choices |
| [KeepOrder.lean](KeepOrder.lean) | Preserving the exact involution count inside a subgroup |
| [OrderSplit.lean](OrderSplit.lean) | Branching on the ambient order after rounding the support budget |
| [Program.lean](Program.lean) | Induction from a family of checked paths to a sharp estimate |
| [Schedule0.lean](Schedule0.lean) | Deletion paths with 0 involutions retained |
| [Schedule1.lean](Schedule1.lean) | Deletion paths with 1 involution retained |
| [Schedule2.lean](Schedule2.lean) | Deletion paths with 2 involutions retained |
| [Schedule3.lean](Schedule3.lean) | Deletion paths with 3 involutions retained |
| [Schedule4.lean](Schedule4.lean) | Deletion paths with 4 involutions retained |
| [Schedule5.lean](Schedule5.lean) | Deletion paths with 5 involutions retained |
| [Schedule6.lean](Schedule6.lean) | Deletion paths with 6 involutions retained |
| [SharpRange.lean](SharpRange.lean) | A finite schedule for each involution count suffices through size 146 |
| [ScheduleBook.lean](ScheduleBook.lean) | All seven schedules give the estimates from size ninety-six |
| [SharpProof.lean](SharpProof.lean) | The sharp estimates from size 96 and both conclusions from order 4,558 |
| [IsolatedShare.lean](IsolatedShare.lean) | Strict averaging when a nearly perfect matching has an isolated point |
| [StrictHits.lean](StrictHits.lean) | Strict counting for nonempty matchings missing a vertex |
| [MissingPartner.lean](MissingPartner.lean) | A missing partner unless every element doubles to the same value |
| [RichPairs.lean](RichPairs.lean) | Selecting a subset with at least the original size in pair sums |
| [StrongInternal.lean](StrongInternal.lean) | Restricted sums when doubles vary, in particular for odd order |
| [PowerLabels.lean](PowerLabels.lean) | Applying the prime power generator bound to an elementary divisor list |
| [Orbit2x2x16.lean](Orbit2x2x16.lean) | Excluding size 12 for elementary divisors 2, 2, 16 in 3 segments |
| [Orbit2x32.lean](Orbit2x32.lean) | Excluding size 12 for elementary divisors 2, 32 in 3 segments |
| [Orbit4x16.lean](Orbit4x16.lean) | Excluding size 12 for elementary divisors 4, 16 in 2 segments |
| [Orbit8x8.lean](Orbit8x8.lean) | Excluding size 12 for elementary divisors 8, 8 in 2 segments |
| [Orbit64.lean](Orbit64.lean) | Excluding size 12 for elementary divisors 64 in 3 segments |
| [Order64.lean](Order64.lean) | The exact target for all abelian groups of order 64 |
| [Orbit5x13.lean](Orbit5x13.lean) | Excluding size 12 for elementary divisors 5, 13 in 3 segments |
| [Order65.lean](Order65.lean) | The exact target for all abelian groups of order 65 |
| [Orbit2x3x11.lean](Orbit2x3x11.lean) | Excluding size 12 for elementary divisors 2, 3, 11 in 5 segments |
| [Order66.lean](Order66.lean) | The exact target for all abelian groups of order 66 |
| [Through69.lean](Through69.lean) | Both statements and the cyclic formula through order 69 |
| [Frame.lean](Frame.lean) | Fixed width blocks for simultaneous subset-sum searches |
| [FrameArithmetic.lean](FrameArithmetic.lean) | Addition and multiplication with no carry between adjacent blocks |
| [Stripes.lean](Stripes.lean) | Constant masks and selectors repeated across the blocks |
| [ByteProduct.lean](ByteProduct.lean) | Extracting the sum of sixteen byte counters by a multiplication |
| [ReadFrame.lean](ReadFrame.lean) | Extracting a field simultaneously from each block |
| [ParallelCount.lean](ParallelCount.lean) | Computing all support sizes in a single array |
| [PackedState.lean](PackedState.lean) | Meaning of a block reached by a zero-sum free set |
| [BlockLimits.lean](BlockLimits.lean) | Upper bounds on the bit count in every surviving state |
| [KeepSlot.lean](KeepSlot.lean) | Retaining every block from a hypothetical free completion |
| [MarkedBlocks.lean](MarkedBlocks.lean) | Selectors and occupancy flags for moving entire blocks |
| [JoinBlocks.lean](JoinBlocks.lean) | A checked disjoint union of two arrays of occupied blocks |
| [Slide.lean](Slide.lean) | Shifting active blocks to fill empty positions |
| [Stamp.lean](Stamp.lean) | Adding auxiliary positions to an array without changing a live state |
| [Compact.lean](Compact.lean) | Compacting the surviving blocks by a checked sequence of shifts |
| [DoubleLane.lean](DoubleLane.lean) | Applying one checked translation to both masks in each block |
| [BlockUpdate.lean](BlockUpdate.lean) | Updating the masks and decrementing the number still needed |
| [SelectBranch.lean](SelectBranch.lean) | Following a hypothetical solution into one of the two halves |
| [VectorSearch.lean](VectorSearch.lean) | A simultaneous search that preserves all possible completions |
| [EncodeState.lean](EncodeState.lean) | The first block records the existing prefix and the target count |
| [BatchRoute.lean](BatchRoute.lean) | Using simultaneous search when all fields fit |
| [DualBranch.lean](DualBranch.lean) | Both choices of a direction in a simultaneous search step |
| [Orbit2x5x7.lean](Orbit2x5x7.lean) | Excluding size 12 for elementary divisors 2, 5, 7 in 8 segments |
| [Order70.lean](Order70.lean) | The exact target for all abelian groups of order 70 |
| [Orbit2x2x2x3x3.lean](Orbit2x2x2x3x3.lean) | Excluding size 12 for elementary divisors 2, 2, 2, 3, 3 in 9 segments |
| [Orbit2x2x2x9.lean](Orbit2x2x2x9.lean) | Excluding size 12 for elementary divisors 2, 2, 2, 9 in 10 segments |
| [Orbit2x3x3x4.lean](Orbit2x3x3x4.lean) | Excluding size 12 for elementary divisors 2, 3, 3, 4 in 8 segments |
| [Orbit2x4x9.lean](Orbit2x4x9.lean) | Excluding size 12 for elementary divisors 2, 4, 9 in 11 segments |
| [Orbit3x3x8.lean](Orbit3x3x8.lean) | Excluding size 12 for elementary divisors 3, 3, 8 in 6 segments |
| [Orbit8x9.lean](Orbit8x9.lean) | Excluding size 12 for elementary divisors 8, 9 in 11 segments |
| [Order72.lean](Order72.lean) | The exact target for all abelian groups of order 72 |
| [RegularOrders.lean](RegularOrders.lean) | Ordinary targets without an upper cutoff |
| [Orbit3x5x5.lean](Orbit3x5x5.lean) | Excluding size 12 for elementary divisors 3, 5, 5 in 7 segments |
| [Orbit3x25.lean](Orbit3x25.lean) | Excluding size 13 for elementary divisors 3, 25 in 6 segments |
| [Order75.lean](Order75.lean) | The stricter noncyclic bound at the second exceptional order |
| [Orbit7x11.lean](Orbit7x11.lean) | Excluding size 13 for elementary divisors 7, 11 in 9 segments |
| [Order77.lean](Order77.lean) | The exact target for all abelian groups of order 77 |
| [Orbit2x3x13.lean](Orbit2x3x13.lean) | Excluding size 13 for elementary divisors 2, 3, 13 in 17 segments |
| [Order78.lean](Order78.lean) | The exact target for all abelian groups of order 78 |
| [Through79.lean](Through79.lean) | Both statements and the cyclic formula through order 79 |
| [PartitionTree.lean](PartitionTree.lean) | Splitting the largest tasks into independently checkable searches |
| [TreeCoverage.lean](TreeCoverage.lean) | Following a putative completion through every splitting strategy |
| [GuidedThird.lean](GuidedThird.lean) | All splitting strategies must encounter any actual witness |
| [TreeChecks.lean](TreeChecks.lean) | Combining catalogue checks to exclude a given cardinality |
| [GuideSlices.lean](GuideSlices.lean) | Checking an individual catalogue in pieces |
| [Orbit2x2x2x2x5.lean](Orbit2x2x2x2x5.lean) | Excluding size 13 for elementary divisors 2, 2, 2, 2, 5 in 20 segments |
| [Orbit2x2x4x5.lean](Orbit2x2x4x5.lean) | Excluding size 13 for elementary divisors 2, 2, 4, 5 in 14 segments |
| [Orbit2x5x8.lean](Orbit2x5x8.lean) | Excluding size 13 for elementary divisors 2, 5, 8 in 18 segments |
| [Orbit4x4x5.lean](Orbit4x4x5.lean) | Excluding size 13 for elementary divisors 4, 4, 5 in 11 segments |
| [Distinguished.lean](Distinguished.lean) | A distinguished representation stays unique on each part |
| [MarkedBand.lean](MarkedBand.lean) | Representable sums in one coset with a marked count |
| [JoinBands.lean](JoinBands.lean) | Combining the costs across disjoint rows |
| [CosetCoordinates.lean](CosetCoordinates.lean) | Offsets of a row and its distinguished subset |
| [OrdinaryBand.lean](OrdinaryBand.lean) | Restricted sums for an arbitrary chosen number of terms |
| [KernelBand.lean](KernelBand.lean) | Counting the unrestricted row in the kernel |
| [OrientRows.lean](OrientRows.lean) | Passing to a signed set and a distinguished subset |
| [PrimeFibre.lean](PrimeFibre.lean) | Describing a quotient by a subgroup of prime order |
| [PartitionRows.lean](PartitionRows.lean) | Partitions of the oriented subset by quotient element |
| [RowSums.lean](RowSums.lean) | Summing bounds over any finite family of row labels |
| [ChooseSigns.lean](ChooseSigns.lean) | Orienting the nonzero rows toward a chosen set of labels |
| [CountRows.lean](CountRows.lean) | The inequality for a fixed vector of row counts |
| [RowProfile.lean](RowProfile.lean) | Projecting an arbitrary free set along a prime subgroup |
| [NearFive.lean](NearFive.lean) | A centered choice in two opposite pairs modulo five |
| [FifthInequality.lean](FifthInequality.lean) | Rounding at a prime quotient of order five |
| [FiveArithmetic.lean](FiveArithmetic.lean) | The triangular inequality including the possibility of an empty row |
| [FiveRows.lean](FiveRows.lean) | The two nonzero rows in a quotient of order five |
| [QuotientFive.lean](QuotientFive.lean) | The sharp triangular bound at five times a prime |
| [SevenCells.lean](SevenCells.lean) | Two centered tables for a quotient of order seven |
| [Recentering.lean](Recentering.lean) | Translating the three centered counts |
| [ThreeSevenths.lean](ThreeSevenths.lean) | Keeping the improvement from an alternative count vector |
| [SevenSquares.lean](SevenSquares.lean) | Rounding and estimating the contributions at quotient order seven |
| [SevenArithmetic.lean](SevenArithmetic.lean) | All distributions of the three nonzero pairs modulo seven |
| [SevenRows.lean](SevenRows.lean) | Recovering the three count variables in a quotient of order seven |
| [QuotientSeven.lean](QuotientSeven.lean) | The sharp triangular bound at seven times a prime |
| [DoubleQuotient.lean](DoubleQuotient.lean) | A cyclic quotient of order twice an odd prime |

The formal argument for the cyclic group of order $4p$ uses an alternative to the final part of [projection.md](projection.md). Let the rows at residues zero and two have sizes $a,b$. For sums using just these rows let $x,y$ denote the numbers of field values at residues zero and two. Set $T_{-1}=0$. Then
$$
 x\ge1+T_a+T_{b-1},\quad
 x\ge1+T_a+T_b\ \text{ or }\ y\ge1+T_a+T_{b-1}.
$$
If $(2,0)$ occurs it repairs the parity. Otherwise take a polynomial $P$ with roots at the nonempty even sums and interpolate its values on the odd sums by $R$ of degree less than $y$ when $y>0$. In the signed grid let $U$ be the product of the variables in the second row and $c$ its value at the positive point. Use $2cP+(U-c)R$ on the subset-sum coordinate, taking $R=0$ if $y=0$. At surviving grid points $U=\pm c$, so only the positive point remains. The degree bound gives the alternative above. Orient the two odd rows into one of size $n$ with $t$ marked terms. The count nearest $n/2$ congruent to $t$ modulo four is usable with the stronger bound on $x$. If both fibres have the common lower bound it is enough to match the count modulo two. A count different from $t$ gains the strict inequality in `fibre_capacity`. The integer estimates in `fourth_square` include all small cases and give $(a+b+n)^2<8p$.

[verify_lean.py](verify_lean.py) builds in a fresh directory, checks the source identity, inventories the theorem names, and requires a `#print axioms` report for each. It rejects diagnostics, missing reports and dependencies outside `propext`, `Classical.choice`, `Quot.sound`. The gap in the universal Lean proof consists of the two hypotheses of [FiniteInputs.lean](FiniteInputs.lean). The mathematical proof uses the CPU exclusions and projection and descent tables in those ranges. Those computations have no end-to-end kernel certificate.

## 6. Reproduction

### Checkpoint verification

The [checkpoint log](checkpoint.log) separates an earlier short replay and independent checks from the quick checks run for this commit. The latter included the native and scalar test suites, all 18 binary rows, the group inventory and ten mutations, regeneration of 41 Lean search tables, and the saved axiom audit. The uncompressed descent certificate has SHA-256 `e2517930fe6e5bb2266aa151c5470c7e8da83011f021ef836bea15656d59bbb4`. Its compressed copy was checked byte for byte after decompression. [triple_checks.jsonl](triple_checks.jsonl) preserves the 125 extension records for orders 129 through 192, with each row giving the instance index, factors, maximum, initial triples, subsequent trials and number of rejected false exclusions.

Three auxiliary runs were stopped at the checkpoint. The duplicate CPU run had reproduced 106 records exactly, including trial counts. [extra_checks.jsonl](extra_checks.jsonl) preserves 17 completed checks of size 26 for selected groups of orders 322 to 336. Its fields are the invariant factors, size, trial count and returned witness, with `null` denoting no witness. These used a resumable search with policy 4 and seed 7. The third run was optimizing the order of branches for Lean. None of these additional runs is needed for the proof. No partially explored group is counted. A full replay of every upper exclusion was not repeated at this checkpoint.

For quick checks after the environment setup, use

```bash
python3 -B verify_lean.py --audit-log
python3 -B orbit_tables.py
python3 -B inventory.py
python3 -B replay.py --only-search --strict-counts
```

The first command reads the saved output without invoking Lean. For independent review run the clean build and full replay below.

Run in this directory using Python 3.11 or later, a C++20 compiler, and the indicated upstream checkout with its Lean dependencies already built. The Python code uses only the standard library. Each command is independent unless explicitly described as using output from another command.

```bash
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 NUMEXPR_NUM_THREADS=2
export PATH="$HOME/.elan/bin:$PATH"
python3 -B verify_lean.py
python3 -B orbit_tables.py
python3 -B replay.py
python3 -B replay.py --full
python3 -B audit_small.py --maxima
```

The first command after setup runs `lake env lean -j2` once per proof module from `/tmp/formal-conjectures` and writes [lean.log](lean.log). The second reconstructs the pair search tables and verifies that they agree with the Lean sources. These tables only guide the proof search. The short replay builds native and scalar checkers, tests known positive and negative cases, recomputes the binary products and growth recurrence, independently checks the witness tables and all order types, and performs a direct enumeration through 48. The full command includes the shorter checks, the second enumeration of the initial selections, regeneration of the descent certificate and the large finite searches from scratch. It compares their results with the recorded tables. The short replay is optional when running the full one. Allow many CPU hours for the latter. Use `--workers 2` for two concurrent group searches. Use `--portable` for scalar shifts on a compiler without the native architecture flag. The C++ search also selects the scalar path when the required AVX-512 features are unavailable. The recorded build uses GCC 14.2.0. Use `--strict-counts` to require the same number of trials. Equal-score ordering in `std::sort` can differ across standard libraries.

The last command adds the independent triple check through order 192. The ordinary triple check ends at 128. We ran the first 247 instances and two disjoint batches of the remaining 125 with the same sources. The combined totals are 307,263 initial triples and 57,327,154,291 further tests.

The independent subset enumeration in [independent.py](independent.py) tracks only the negatives of ordinary subset sums. At a node it may insert exactly the remaining labels that are absent from this set. It uses no automorphisms, sign reduction, guessed lower bounds or target cardinality. Through order 48 it examines 56,125,098 free sets including the empty sets in all 82 types. It also rechecks 558 legacy lower-witness entries with coordinate arithmetic, enumerates the saturated small kernels, and tests eight deliberately corrupted versions of the primary table. For larger groups a row with a trial count is not a proof certificate. Re-running the exhaustive algorithm is necessary to check the negative result.

The short replay checks the projection table and runs the stricter small-order profile on **all** 241 group types from 6 through 128, including the prime-power types. It verifies the large-order calculation by two implementations. [growth.py](growth.py) and [audit_growth.cpp](audit_growth.cpp) produce identical integer lower bounds. [threshold.py](threshold.py) recomputes and compares [certificate.json](certificate.json), using [intervals.py](intervals.py) and [spectral.py](spectral.py). [audit_threshold.py](audit_threshold.py) imports none of their code. It checks the growth and density bounds, all finite deletion paths and 386,253 kernel and height combinations, and rejects eight altered certificates. [constants.py](constants.py) checks the rational inequalities for the infinite induction. [audit_descent.py](audit_descent.py) reuses the independent interval arithmetic and checks the fixed-order certificate without importing [descent.py](descent.py) or the corresponding C++ program. It rejects nine invalid inputs and runs [cubes.py](cubes.py), which checks the initial selections and rejects three further mutations. The second enumeration [audit_cubes.py](audit_cubes.py) has its own implementation and group encoding. It verified all 111 jobs over 16,531,275 triples and 7,810,505,168 five-axis sets and rejected three altered inputs. [lift_checks.py](lift_checks.py) also enumerates 50,475 symmetric sets in groups of pairs with kernel size times height at most 8. On the 48,010 generating examples it performs 384,080 direct checks of the word bounds. All Python entry points reject `-O`, and all new C++ verifiers reject `NDEBUG`.

## 7. References and review status

The problem is [Han, Liu and Zhong, *Zero-Sum Free Subset Sums and Olson Constants*, arXiv:2612.03591v2](https://arxiv.org/abs/2612.03591v2). The distinction between sufficiently large orders and all orders matters. The effective argument builds on greedy growth and endpoint ideas in that paper and [Liu, *The minimum number of subset sums of a zero-sum-free set*, arXiv:2610.38373v2](https://arxiv.org/abs/2610.38373v2). It does not use the reported computational threshold of 185 in Liu's Appendix A. The additional citations and hypotheses appear in [effective.md](effective.md).

Two or three independent blind referee rounds are still needed before publication. The replays and cross-checks in this directory were performed as part of the same attempt. In particular the search completeness argument, the lift estimates, the endpoint tests, and the correspondence of the numerical checks to each proof should receive separate scrutiny.
