# Kourovka 20.100 — distinct indexed powers

**Round 6 · CANDIDATE_PAPER_PROOF.** I obtain an affirmative answer for the original assertion, for all positive integers \(n\) and arbitrary groups \(G\) satisfying its order hypothesis. The proof combines mathematical arguments with finite exact computations. It has not been verified end to end in Lean.

**The new step is [Sections 32–37](#round6).** The entire interval left by Round 5 follows from one estimate on a near matching. Pairing directed edges across layers produces short walks with controlled errors. The resulting character bound and a pair of reachability searches give the final matching. No enumeration of the 82,734,426,425 potential pairs left by Round 5 is required.

[Section 38](#assembly6) gives the complete case split, dependencies, reproduction commands and verification scope. The earlier sections are retained as the research record. Historical commands refer to the original file layout. For current build instructions and the full list of Lean modules see the [reproduction guide](README.md). Statements of open ranges below through Section 31 describe the ends of those earlier rounds. In particular, the auxiliary rank questions need not be resolved for this proof.

## 1. What the statement requires

The [reference statement](original.lean.txt) agrees with `FormalConjectures/Kourovka/20_100.lean` up to line endings. The import `FormalConjecturesUtil` supplies Mathlib and metadata. The group operations, `Finset`, `Fin`, `Function.Injective` and `orderOf` in the formula are standard. Mathlib's `GroupTheory/OrderOfElement.lean` defines the order as a minimal period, with zero for infinite order. The identity has order one.

An injection from `Fin n` into the \(n\)-element set \(A\) is a bijection onto \(A\). Equivalently assign distinct exponents from \([n]=\{1,\ldots,n\}\) to the members of \(A\), with distinct powers. Group exponents start at one. Matrix columns start at zero. The condition applies to **all** elements of \(G\), including powers of members of \(A\).

The source is [Sun, Conjecture 4.1](https://arxiv.org/pdf/1811.10503). [Ma](https://arxiv.org/abs/2611.13582) uses the finite cyclic subgroup partition and proves finite-group cases through \(n=6\). [Li's preprint record](https://aixiv.online/abs/2612.07243) also reports small and effective large ranges. I did not use its numerical threshold or its certificates.

## 2. Group structure

If \(x\) has finite order \(m>1\), every divisor \(d>1\) of \(m\) occurs as the order of \(x^{m/d}\). Thus all prime divisors of \(m\) exceed \(n+1\). For \(1\le i\le n\), \(\gcd(i,m)=1\), so \(x^i\) generates the same cyclic subgroup as \(x\). A positive power of an infinite-order element has infinite order. Hence finite nonidentity elements from different generator classes cannot collide, and the identity cannot collide with anything else. This uses no commutativity between different elements.

For the infinite-order elements define
\[
  x\prec y\quad\Longleftrightarrow\quad x^j=y^i
       \text{ for some }0<i<j .
\]
The relation is irreflexive on these elements. It is transitive since \(x^j=y^i\) and \(y^\ell=z^k\), with \(i<j,\ k<\ell\), give \(x^{j\ell}=z^{ki}\). Only iterated powers of single elements are used. Sort the elements by their numbers of predecessors in the finite set, breaking ties arbitrarily. If \(x\prec y\), the predecessors of \(x\), as well as \(x\) itself, precede \(y\), so this sorting respects the relation. Assign any given positive distinct exponents in increasing order. A collision \(x^i=y^j\) with \(i<j\) would force \(y\prec x\), a contradiction. This also works in the presence of the identity, which can be treated separately.

## 3. One spare position

The following argument adapts [Di and Peng, Lemma 2](https://arxiv.org/pdf/2612.26628) to multiplicative notation. It works in any abelian group \(H\). Labels may repeat.

**Lemma.** Given \(s\) labels in \(H\) and at least \(s+1\) available positions in \(H\), one may assign distinct positions \(b_i\) to the labels \(a_i\) with the products \(b_i a_i\) distinct.

Suppose several labels have been placed, and the next is \(a\). Choose two unused positions \(u,v\) and set \(c=uva\). Draw a directed edge
\[
 b_i\longrightarrow c/(b_i a_i)
\]
for each placed label. Both in- and outdegrees are at most one. The component ending at \(u\) is a path, possibly just \(u\), and it cannot contain the other unused position \(v\). Reverse this path. Reversing the edge from \(b\) to \(c/(ba_i)\) preserves its label \(a_i\), since the reverse endpoint under the same rule is \(b\). All positions on the path were occupied except \(u\), so no disallowed position is introduced. Distinct tails and heads still encode distinct positions and products. Now \(u\) has indegree zero, so \(c/u=va\) is an unused product. Place \(a\) at \(v\). This induction proves the lemma.

**Moving a hole.** If \(u\) is unused in a nonempty valid assignment, choose any used product \(z\) and take \(c=uz\). The edge for \(z\) ends at \(u\). Reversing that nonempty path fills \(u\) and frees a previously used position.

For a finite generator class of order \(m\), fix a generator \(g\). Its members \(g^{a_i}\) are indexed by distinct units modulo \(m\). The available exponents in \([n]\) are also distinct units modulo \(m\). Equality of powers is exactly equality of \(b_i a_i\) modulo \(m\). Apply the lemma in the abelian group \((\mathbb Z/m\mathbb Z)^\times\).

Consequently, whenever there is an extra exponent, process all the finite nonidentity classes in turn, using their own unit groups. There is always slack for the class being processed. The infinite-order elements and the identity can then use any remaining positions, by Section 2. Even without an extra exponent, the same argument works if at least one infinite-order element or the identity is present. Lean checks these statements as `spare_arbitrary` and `identity_or_infinite`.

## 4. Repairing a repeated projection

Suppose a model gives each label \(x\) a value \(a(x)\in H\), and each position \(i\) a distinct value \(b(i)\in H\), in an abelian group. Assume an actual collision always implies equality of the modeled products. Suppose two different labels \(x,y\) have \(a(x)=a(y)\), but their actual outputs at each fixed position are different.

Leave \(x\) aside and use the spare-position lemma to place all other labels, making their modeled products distinct. Put \(x\) in the remaining position. Its modeled product can equal at most one of the others, and it cannot equal the one at \(y\)'s position because the positions have distinct modeled values. If there is an actual collision, interchange \(x\) and \(y\). The modeled product at each position stays the same. The only possible colliding pair of positions is unchanged, and precisely one actual output in that pair has changed. This gives a full pairing. Lean checks this as `model_pairing`.

There are three useful applications.

1. Within one class of order \(m\), reduce the generator coordinates and positions modulo any prime \(p\mid m\). If two coordinates coincide modulo \(p\), the repair applies. At a fixed position the two actual powers differ because its exponent is a unit modulo \(m\).
2. For two different classes with a common divisor \(d>1\) of their orders, reserve both classes for last. Choose one of their selected members as generator in each class. Reduce both sets of coordinates modulo \(d\). Both chosen generators have coordinate \(1\). A collision between classes is impossible, and within either class a collision implies equal modeled products. The repair applies to their union. All other elements can first be placed using slack. The Lean theorem `shared_divisor` also covers the same-class variant with a coordinate congruent to \(1\) modulo \(d\).
3. If a homomorphism of abelian groups is injective on the positions but identifies two labels, it gives a full pairing by this lemma. This is `repeated_projection`.

**Squarefree reduction.** In a counterexample every member of \(A\) must have nontrivial finite order. Different classes have pairwise coprime orders, and in each class reduction modulo any prime divisor is injective on its generator coordinates. Select one prime \(p_C\) for each class \(C\). In the direct product of the additive groups \(\mathbb Z/p_C\mathbb Z\), replace a member of \(C\) by its reduced coordinate on that axis, zero elsewhere. The new entries are distinct. Every original collision would survive this replacement, so a solution in the new group would solve the old one. The new group is cyclic of squarefree order by the Chinese remainder theorem. It has no forbidden orders, since all the chosen primes exceed \(n+1\).

## 5. The last class and the precise prime problem

Choose any class \(C\) of size \(k\). Reserve positions \(1,\ldots,k-1\). Assign the other \(n-k\) elements to positions in \(\{k,\ldots,n\}\), using the spare-position result. Exactly one position \(t\in[k,n]\) remains there. The last class now has positions
\[
                    B_{k,t}=\{1,\ldots,k-1,t\}.
\]
Choose \(p\mid |\,\langle C\rangle\,|\) prime. Reduction to \(\mathbb F_p^\times\) either gives a repeated label, already handled, or a \(k\)-element set \(X\). In the latter case it suffices to pair \(X\) bijectively with \(B_{k,t}\) so that all products are distinct in the field. The absence of collisions modulo \(p\) ensures the absence of collisions modulo the full class order.

If \(C\) is a smallest class, then either \(k=n\), in which case \(t=n\), or \(2k\le n\). Exactly this sufficient condition is defined as `PrimeBlocks n` and its implication for the original group is proved as `prime_reduction`. The condition that a \(k\)-set of positions contains every positive integer below \(k\) is equivalent to the displayed form. A failure in an arbitrary auxiliary block with \(k<n\) would not alone disprove the original problem.

## 6. An algebraic test

For a tuple \(b\) of length \(k\), let \(V(b)_{ij}=b_i^j\) with columns \(0\le j<k\), and write \(P(b)=\operatorname{per}V(b)\). Over any commutative ring,
\[
 \sum_{\sigma\in S_k}\det V\big((a_i b_{\sigma(i)})_i\big)
           =\det V(a)\,P(b).
\]
Expand the determinant on the left. For each fixed row permutation \(\tau\) in the expansion, the other permutation \(\sigma\circ\tau\) runs over the whole symmetric group. Summation over it gives \(P(b)\), and the remaining signed sum is \(\det V(a)\). Over a field, if \(a\) is injective and \(P(b)\ne0\), at least one determinant on the left is nonzero. Its products are distinct.

For any positive integer \(q\), apply the map \(z\mapsto z^q\) in \(\mathbb F_p^\times\). If the \(b_i^q\) are distinct and \(P((b_i^q)_i)\ne0\), we have a solution for **every** \(k\)-set of labels. When the powered labels are distinct use the identity. When they repeat use Section 4, since the original labels are distinct. No coprimality of \(q\) with \(p-1\) is required. In Lean these steps are `sum_pairing_dets` and `power_sieve`.

For integer positions \(B\), put
\[
 P_q(B)=P((b^q)_{b\in B}),\qquad
 D_q(B)=\prod_{b<c\text{ in }B}(c^q-b^q).
\]
Thus any bad prime \(p>\max B+1\) divides \(P_1(B)\) and also \(D_q(B)P_q(B)\) for every tested \(q\). The first integer is positive, so there are only finitely many candidates for this block. The sieve takes gcds over the integers and discards factors at most the lower bound on \(p\). Stopping after any collection of powers is safe provided all surviving primes are checked.

This also makes the squarefree reduction a finite search for each fixed \(n\). For every class in a counterexample its chosen prime must divide at least one \(P_1(B_{k,t})\) for \(k\le t\le n\), by reserving that class for last. There are finitely many such integers, class sizes and projected subsets.

### Removing the bound on \(t\)

Fix \(k\ge3\) and use a variable \(T\) for the last position. Let \(F(T)=P_1(B_{k,T})\) and \(Q_q(T)=P_q(B_{k,T})\). Define
\[
 V_q=\prod_{1\le i<j<k}(j^q-i^q),\qquad
 R_{q,i}(T)=\frac{T^q-i^q}{T-i}.
\]
For \(k\le t\le p-2\), all \(t-i\) with \(1\le i<k\) are nonzero modulo \(p\). Consequently a bad prime divides the integer
\[
 V_q\,\operatorname{Res}(F,Q_q)\,
         \prod_{i=1}^{k-1}\operatorname{Res}(F,R_{q,i})
\]
for each \(q\). Indeed, if \(V_q\) is nonzero modulo \(p\), then \(t\) is a common root of \(F\) and at least one of the other displayed polynomials modulo \(p\). The integer Sylvester determinant therefore vanishes modulo \(p\). This implication still holds if a leading coefficient vanishes modulo \(p\). Taking gcds again leaves a finite set of primes. For each one the code checks all \(k\le t\le p-2\) against the actual polynomials. For \(k=1\) the claim is immediate, and for \(k=2\) the permanent is \(1+t\), nonzero in the required range.

### Exact evaluation and verification

The codes `sieve.py` and `resultants.py` use the signed formula
\[
 2^{k-1}P(b)=
 \sum_{\epsilon_0=1,\ \epsilon_1,\ldots,\epsilon_{k-1}\in\{-1,1\}}
   \left(\prod_j\epsilon_j\right)\prod_i\left(\sum_j \epsilon_j b_i^j\right).
\]
In the expansion, the sign sum forces every \(j>0\) to occur an odd number of times. The remaining one occurrence must be \(j=0\), since adding one occurrence to any other index would make it even. Thus precisely the permutation terms survive. Gray-code enumeration changes one sign at a time. The polynomial variant leaves the final factor symbolic and accumulates each coefficient. All divisions by \(2^{k-1}\) are checked for exactness. The resultants are computed over \(\mathbb Z\).

For \(3\le k\le20\) the resultant calculation leaves **18** triples \((k,p,t)\). Of these, 15 have \(p\le23\). The program checked **1,320** dilation orbits accounting for **21,997** sets across these triples. The remaining three certificates are

| \(k\) | \(p\) | \(t\) | \(q\) | \(P_q(B_{k,t})\bmod p\) |
|---:|---:|---:|---:|---:|
| 15 | 71 | 36 | 9 | 52 |
| 16 | 211 | 202 | 11 | 133 |
| 18 | 211 | 202 | 11 | 20 |

All three powers are coprime to \(p-1\). This proves the Round 1 uniform result through size 20.

An additional fixed-position run for \(n\le20\) used 146 blocks. It left 19 prime/block pairs, covering **1,606,436** sets in **73,710** orbits. These checks partly overlap the uniform calculation. The verifier enumerates all subsets containing \(1\), constructs every scaling orbit, checks disjointness and checks the total count against \(\binom{p-1}{k}\). Every orbit intersects this list because a nonempty set can be scaled by the inverse of one of its elements. For each representative a backtracking search chooses one unused position and one unused product per label. The resulting permutation and products are checked again in field coordinates.

For \(k=21,22,23,24,25\), \(B=[k]\), the gcd of \(P_1(B)\) and \(D_2(B)P_2(B)\) has no prime divisor above \(k+1\). This handles the one-class cases. If there are at least two classes and \(n\le25\), some class has size at most 12, covered by the uniform calculation. This was the Round 1 bound. Section 9 now handles every size with more than one class.

### An additional restriction on candidate primes

Write \(p-1=2^v m\) with \(m\) odd. If \(b\mapsto b^{2^v}\) separates a block of positions, the block works for every set of labels. Repeated images of labels are covered by Section 4. Otherwise both sets project injectively into the cyclic subgroup of order \(m\). Embed that group into the multiplicative group of a field of characteristic two, choosing \(s\) with \(m\mid 2^s-1\) and using \(\mathbb F_{2^s}\). In characteristic two the permanent is the determinant, so the identity in Section 6 gives the required matching. This is the usual characteristic-two argument for odd cyclic groups, applied after projection. In particular a single-class counterexample with \(p\equiv3\pmod4\) requires \(p<2n+1\), since otherwise no two elements of \([n]\) are negatives of each other modulo \(p\).

## 7. Weighted determinants (Round 2)

Here and below a prime block has length \(k\), labels \(x_i\) and positions \(b_i\), indexed from zero for determinant expansions. The \(x_i\) are distinct and nonzero. In this section they belong to a field \(K\). Write
\[
   \Delta(y)=\det(y_i^j)_{i,j=0}^{k-1},\qquad
   D_x(E)=\det(x_i^{E_j})_{i,j=0}^{k-1}.
\]
The order of the exponent list \(E\) matters. For a set of indices \(J\), use
\[
   P_J(U)=\operatorname{per}(u^j)_{u\in U,\ j\in J},\qquad |U|=|J|.
\]
Write \(P(U)\) for consecutive exponents starting at zero and take the empty permanent to be one.

### 7.1. A weighted identity

For arbitrary nonnegative integer weights \(w_i\), one has
\[
\begin{split}
 &\sum_{\sigma\in S_k}\operatorname{sgn}(\sigma)
  \left(\prod_i x_{\sigma(i)}^{w_i}\right)
  \Delta((b_i x_{\sigma(i)})_i)\\
 &=\sum_{\tau\in S_k}\left(\prod_j b_{\tau(j)}^j\right)
                 D_x((j+w_{\tau(j)})_j). \tag{1}
\end{split}
\]
Indeed, in the determinant on the left let \(\tau(j)\) be the row receiving exponent \(j\). Put \(\pi=\sigma\circ\tau\). The two signs multiply to \(\operatorname{sgn}(\pi)\), and summing over \(\pi\) gives the right determinant. A failure of the matching problem makes **every** such expression zero.

[Shift.lean](Shift.lean) proves (1) over every commutative ring as `weighted`. It also proves how to discard repetitions, sort exponents with their signs, and use a linear system whose kernel has zero in the coordinate corresponding to \((1,2,\ldots,k)\). This coordinate of the determinant vector is \((\prod_i x_i)\Delta(x)\ne0\). See `rank_test` and [the axiom reports](Shift.lean.log). The checks of the particular combinatorial patterns and integer matrices below are separate from Lean.

### 7.2. Two weights and a coefficient gap

Give \(s\) positions \(U\) weight 1 and the remaining positions \(V\) weight 0. In the order of the exponents on the right of (1), a 1 followed by a 0 repeats a shifted exponent. The only surviving word is \(0^{k-s}1^s\). Its exponent list consists of \(0,\ldots,k\) with \(k-s\) omitted. This determinant equals \(e_s(x)\Delta(x)\), where \(e_s\) is the elementary symmetric polynomial. To see this, expand the ordinary Vandermonde after appending a variable \(Z\) as the last row and compare the coefficient of \(Z^{k-s}\) with \(\Delta(x)\prod_i(Z-x_i)\). The assignments of exponents inside the two parts factor. Thus failure implies
\[
        e_s(x)\,P(U)\,P(V)=0. \tag{2}
\]
We cancelled the nonzero factor \(\Delta(x)\prod_{u\in U}u^{k-s}\), assuming the positions nonzero.

A second elementary fact will be useful. Let \(X\) be \(k\) distinct complex \(N\)-th roots of unity, with \(0<k<N\), and put \(d=N-k\). Then \(\prod_{x\in X}(1+xZ)\) has **no run of \(d\) zero coefficients** among indices \(1,\ldots,k\). Multiply by the corresponding polynomial for the complement, of degree \(d\) with constant term 1. The product is \(1-(-Z)^N\). The coefficient recurrence would propagate any such run forward to index \(k\), contradicting the nonzero leading coefficient.

## 8. An infinite family from reduction in characteristic two

**Theorem.** If any member of \(A\) has finite order divisible by a prime \(p\not\equiv1\pmod8\), the original ordering exists, for every \(n\).

We prove a permanent lemma first. Work in a cyclic group of order \(N=2^v m\), \(m\) odd, embedded as the complex \(N\)-th roots of unity. Call two elements opposite if one is the negative of the other. A fiber below is a coset of the order-\(2^v\) subgroup.

**Lemma.** If \(U\) contains at most two elements in each fiber and no opposite pair, \(P(U)\ne0\).

Work in \(\mathbb Z[\zeta_N]\) modulo a maximal ideal over 2. Such an ideal exists since the ring is free of positive finite rank over \(\mathbb Z\) and the quotient by 2 is a nonzero finite ring. The images of the roots are units. Two roots have the same image exactly when they are in the same fiber. Indeed, the \(2\)-power part reduces to 1, and a nonidentity root of odd order \(h\) cannot reduce to 1 since its geometric sum of length \(h\) is zero.

In each two-element fiber write the pair as \(x,y=x\theta\). The order \(L\) of \(\theta\) is a power of 2 at least 4. Then
\[
 \frac{2}{1-\theta}=1+\theta+\cdots+\theta^{L/2-1}
\]
is integral and reduces to zero. In particular \(2/(y-x)\) is integral and reduces to zero. In the permanent expansion group assignments by the unordered pair of exponents assigned to each pair of rows, keeping the exponents of all singleton rows fixed. Each two-row factor is \(x^i y^j+x^j y^i\). In the determinant it is \(x^i y^j-x^j y^i\), up to a sign for the whole group of assignments. After division by \(y-x\), the difference factor is integral and the sum factor has the same reduction, by the formula for \(2/(y-x)\). Consequently, for \(D\) the product of the within-pair differences, \(P(U)/D\) and \(\Delta(U)/D\) are integral and have equal reductions. Choose the row order consistently, or ignore overall signs in characteristic two. The latter quotient is a product of differences across distinct fibers, so it has nonzero reduction. This proves the lemma.

If \(8\nmid N\), a set without opposites automatically has at most two members in each fiber. Consider the prime block \(B=B_{k,t}\) in \(H=\mathbb F_p^\times\), \(N=p-1\), with \(p>n+1\). For \(p=3\) we have \(n=1\). Otherwise \(N\) is even. Transport the whole problem by a group isomorphism to the complex roots of unity. In particular, the element \(-1\) goes to \(-1\). Field sums of integer representatives used below are taken **before** this transport.

* If \(k>N/2\), then \([k-1]\) contains \([N/2]\), one representative from each opposite pair. Thus \(B\) contains exactly \(b=k-N/2\) complete pairs. For every \(b\le s\le k-b\), split the pairs between two parts and distribute the singletons to obtain sizes \(s,k-s\). Both permanents are nonzero by the lemma. Failure would give \(k-2b+1=N-k+1\) consecutive zero coefficients of the label polynomial by (2), contradicting Section 7.2.
* If \(k\le N/2\), the prefix contains no opposite pair, and \(t\) can create at most one. With no pair the lemma and Section 6 suffice. With one pair we can split it for each \(1\le s\le k-1\). Equation (2) forces all interior \(e_s(x)\) to vanish. Thus \(\prod_i(Z-x_i)=Z^k-c\) for a nonzero \(c\), so the labels form a coset of the subgroup of order \(k\).

To finish the coset case, translate the labels to a subgroup \(L\) of order \(k\). If the positions meet more than one \(L\)-coset, Section 9.3 below gives a pairing. That section uses only the spare-position and projection arguments and the odd-order case of Section 6. Alternatively, one can divide each part by its coset representative and allocate disjoint consecutive pieces of the cyclic ordering of \(L\) to the parts, with matching sizes. Each piece has length strictly less than \(k\), so [Di and Peng, Theorem 1](https://arxiv.org/pdf/2612.26628) or [Hou, Hu and Wang, Theorem 1.1](https://arxiv.org/pdf/2612.18393) gives a matching within it. Different cosets give disjoint products. If the positions occupy one coset they equal it, and for odd \(k\) the diagonal pairing works by squaring. For even \(k\) this cannot happen. The coset would be a subgroup since it contains 1. For \(k=2\) the only possibility is excluded by \(t\le p-2\). For \(k\ge4\) it contains \(2\) and \(k/2\), so it contains \(k\) and equals \([k]\). A nontrivial subgroup sums to zero in \(\mathbb F_p\) by scaling, whereas \(k(k+1)/2\ne0\pmod p\).

This proves the theorem by taking the indicated class last in Section 5. A repeated label modulo \(p\) is already covered by Section 4. In particular **every prime divisor of every selected element order in a counterexample is \(1\bmod 8\)**.

There is also a useful test when \(8\mid N\). If each fiber meets a set \(B\) in at most four points, write \(c_F=|F\cap B|\), \(b_F\) for its number of complete opposite pairs, and
\[
  h(B)=\sum_F\max(0,c_F-2,b_F).
\]
For every \(h(B)\le s\le k-h(B)\) there is a split into parts of size \(s,k-s\) to which the lemma applies. In each fiber separate the opposite pairs and fill up to capacity two per side with singletons. The feasible sizes on one side form the integer interval from \(\max(0,c_F-2,b_F)\) to \(c_F-\max(0,c_F-2,b_F)\), and these intervals add. So failure forces \(e_s(x)=0\) throughout this range, and in particular \(h(B)\le1\) suffices for the prime blocks by the same coset argument.

## 9. Reduction to a single prime-order group

**Theorem.** If \(A\) meets at least two generator classes, the required ordering exists. In particular, the full conjecture is equivalent to the following assertion for prime fields alone.
\[
 \begin{gathered}
 p>n+1,\quad X\subseteq\mathbb F_p^\times,\quad |X|=n\\
 \Longrightarrow\quad\text{there is a listing }x_1,\ldots,x_n
         \text{ of }X\text{ with }x_1,2x_2,\ldots,nx_n\text{ distinct.}
 \end{gathered} \tag{3}
\]
One direction follows by taking the additive group of the field. We prove the converse next.

### 9.1. Lifting a single doubled position

Let \(H\) and \(Q\) be abelian groups, written multiplicatively, and let \(\phi:H\to Q\) be a homomorphism. Take two \(k\)-sets in \(H\), labels and positions, with \(k\ge3\). Suppose the projected positions are distinct except for **one pair**, and some projected label occurs **exactly twice**. Other projected labels may repeat arbitrarily. Then a bijection with pairwise distinct products in \(H\) exists.

Normalize by separately scaling each set so the repeated position and the chosen repeated label both project to \(1\). Write \(u,v\) for the two actual positions over \(1\) and \(x,y\) for the two actual labels over \(1\). The distinct projected positions form a set \(I\) of size \(k-1\). For \(q\in I\setminus\{1\}\) write \(b(q)\) for its unique position lift.

Remove \(x,y\). By Section 3 place the \(k-2\) residual labels on \(I\) with distinct projected products. Write \(R(q)\) for the projected label at a used position \(q\). If the hole is \(1\), move it once by Section 3, possible since \(k\ge3\). Now the hole is \(h\ne1\), and \(R(1)\ne1\).

We arrange that
\[
    R(1)\ne h\quad\text{or}\quad 1\text{ is absent among residual products}. \tag{4}
\]
If both conditions fail, use the path reversal of Section 3 with \(c=h\), removing the used product \(1\). The edge at \(1\) is a loop, because \(h/(1\cdot R(1))=1\). It stays fixed and the path ending at \(h\) is nonempty. The new hole is different from \(1\) and the new residual products omit \(1\). This proves (4), with \(h\) now denoting the current hole.

Use the position \(u\) for the residual label at \(1\) and lift all other assigned positions uniquely. At \(h\) choose between \(x,y\). Both possible products project to \(h\), and at most one residual product projects there. Choose the label giving no collision. Put the other label at \(v\). Its product projects to \(1\), different from \(h\). If it collides, the residual product involved is at a position other than \(1\), since \(R(1)\ne1\). By (4) also \(R(1)\ne h\). Interchange \(u,v\). This changes the colliding extra product, leaves its unique possible opponent unchanged, and changes only one residual product, whose projection differs from both \(1\) and \(h\). All products are now distinct.

[OnePair.lean](OnePair.lean) proves the normalized construction. The theorems `move`, `residual` and `lift_one_pair` verify the reflection, condition (4), and both choices of lifts, respectively. Its witness gives the two orderings of the special pairs, the injective residual positions, their hole and all product inequalities. The unnormalizing scalings and the class argument below are on paper. In [Partial.lean](Partial.lean) only the visibility of the helper `flip_inj` was changed to allow its reuse.

### 9.2. Reserving the last class

By Sections 2–4 we can assume all elements belong to finite nontrivial classes and the labels in each class reduce injectively modulo the chosen prime dividing its order. Take a smallest class \(C\) of size \(k\). If there are two or more classes, \(2k\le n\). When \(k=1,2\), Section 5 and the size-two calculation of Section 6 already suffice. Suppose \(k\ge3\).

Choose \(p\) dividing the order for \(C\), and write \(p-1=2^v m\) with \(m\) odd. For positions and labels in \(\mathbb F_p^\times\) consider the levels
\[
                 z\longmapsto z^{2^j},\qquad 0\le j\le v.
\]
If the labels stay distinct through \(v\), the class can use any set of \(k\) positions. If the positions repeat in the final projection, apply Section 4 with the two sides interchanged. Otherwise both images lie in a cyclic group of odd order, where the characteristic-two argument of Section 6 applies.

Let \(j\ge1\) be the first level at which the labels repeat. If two positions of \([n]\) agree at level \(j-1\), reserve these two and any other positions needed to reserve \(k-1\) in total. Place all other classes on the complement with a spare position by Section 3. Whatever the hole, the \(k\) positions for \(C\) repeat at level \(j-1\) while the labels do not. Section 4 gives a solution.

Otherwise all \(n\) positions are distinct at level \(j-1\). At level \(j\) the collisions of positions form a matching on \([n]\), because squaring has fibers of size at most two. Choose \(k-1\) positions with no such collision, possible since a matching has an independent set of size at least \(\lceil n/2\rceil\). As before, place all other classes with one spare position. Adding that hole to the reserved positions creates **at most one colliding pair** at level \(j\). If there is none, the projected labels repeat and Section 4 applies. If there is one, apply Section 9.1 to the two sets at level \(j-1\) with squaring as \(\phi\). The first repetition among labels is necessarily a double. Distinct products at level \(j-1\) imply distinct products before projection. This proves the multiclass theorem.

In the one-class case use any prime divisor of the class order. A repeated label there is handled by Section 4, and otherwise (3) suffices. This finishes the equivalence. Even when only the one-class case is considered, the projection argument gives a useful necessary condition. In a failed prime block of size \(k\ge3\) both sides must first repeat at the **same** squaring level, and at that level **each side must have at least two double fibers**. The last assertion uses Section 9.1 in either orientation.

### 9.3. A restriction on generated subgroups

The same reasoning proves a more general fact. Suppose a finite cyclic group supplies \(n\) distinct possible positions. We have several nonempty lists of labels in that group, distinct within each list, of total length \(n\). We need distinct products only within each list. With at least two lists this can always be done.

For a smallest list of size at least three, apply Section 9.2 with the 2-part of the order of the cyclic group. The only properties used are the bound of two on the size of a squaring fiber, the odd-order argument, and the spare-position lemma. A list of size one can be taken last. If the smallest size is two, reserve one position and fill the other lists with one spare. For two distinct labels \(a,b\) and two distinct slots \(u,v\), both assignments can fail only if \(a/b=u/v=v/u\). Thus for fixed \(u\) there is at most one bad \(v\). If the final hole is bad, move it once using any one of the other lists. This produces a different hole and finishes the proof.

In particular, for two \(k\)-sets \(X,B\) in a cyclic group, write \(L_X=\langle x/x':x,x'\in X\rangle\) and likewise \(L_B\). **Failure requires \(L_X=L_B\)**. Indeed, scale \(X\) into \(L_X\) and partition \(B\) by its \(L_X\)-cosets. If there is more than one part, divide each part by its representative. Use the points of the scaled \(X\) as the available positions and the normalized parts as the lists. The preceding result applies, and distinct cosets give disjoint products after undoing the normalizations. Thus \(L_B\subseteq L_X\) in a failure, and symmetry gives the reverse inclusion.

This also supplies a self-contained coset argument for Section 8. More generally, in (3) we may restrict a failed instance to \(L=\langle1,\ldots,n\rangle\le\mathbb F_p^\times\) by scaling \(X\). Necessarily \(8\mid |L|\). If \(n>(p-1)/2\) then \(L\) is the full group by its size. Otherwise \([n]\) contains no opposite pair and Section 8's permanent lemma works inside \(L\) whenever \(8\nmid|L|\).

## 9A. Lifting blocks just above half the group order

The next argument is independent of the permanent tests. It also works when \(8\mid p-1\).

**Theorem.** Write \(p=2m+1\). In the one-class case the intervals \([m]\) and, when \(m\ge2\), \([m-1]\) work. For a class of size \(k=m+r\) taken last, \(1\le r<m\), each of the following conditions suffices, uniformly in the last position \(t\).

* \(r=1\).
* \(r\ge2\) and \(\lceil(m+r)/2\rceil>r(r(r-1)+1)\).
* \(m\ge2^{20}\) and \(r\le m/128\).

In particular the final condition covers a range of positive relative width for the one-class problem. There is no congruence restriction on \(p\).

Write the cyclic group of order \(2m\) additively and project onto \(Q=\mathbb Z/m\mathbb Z\). Each residue has two lifts, differing by \(m\). In field notation these lifts differ by a sign. All labels and positions upstairs are distinct on their respective sides. We may suppose the labels are distinct modulo the original prime by Section 4.

**Exactly half.** The positions \([m]\) project bijectively onto \(Q\). If the labels repeat in this projection, Section 4 works. Otherwise they too project bijectively. Pair \(m-1\) projected labels by Section 3 and fill the remaining slot. There is at most one colliding pair. Translate all assigned projected positions by any common \(v\in Q\), using their unique lifts in \([m]\). If the colliding pair always persists upstairs, then for some \(h\ne0\) the lift function \(b:Q\to\mathbb Z/(2m)\) satisfies \(b(u+h)-b(u)=c\) for all \(u\), with \(c\ne0\). This would stabilize the positions by translation. Back in the field this is multiplication by a nonidentity scalar preserving \([m]\), impossible since its field sum is nonzero. The abstract argument for two sections and the nonzero-sum criterion are proved in [Sections.lean](Sections.lean) as `section_pairing` and `no_period`.

**One below half.** More generally, any position set projecting injectively onto all but one residue of a cyclic quotient works if its size is one less than the quotient order. Repeated projected labels are dealt with by Section 4. Otherwise use the spare-position lemma in the full quotient and translate the hole to the required missing residue. This applies in particular to the one-class interval \([m-1]\).

**Setup above half.** The prefix now includes \([m]\), so all projected positions occur. Exactly \(r\) occur twice. Translate the positions so that the set \(D\subset Q\) of doubled positions contains 0. The multiset \(X\) of projected labels has size \(m+r\), each multiplicity at most two. Choose a doubled label \(a\). Set aside one of its two lifts as an extra label for position 0, and set aside one lift each of \(r\) distinct other residues \(T\) to be chosen below. We call the extra occurrence of \(a\) the anchor.

Assign the remaining \(m-1\) labels to the nonzero residues of \(Q\) with distinct projected outputs. Use Section 3 on all \(m\) residues and translate the one hole to 0. Write \(R(u)\) for the projected label placed at \(u\ne0\), and \(w\) for the position of the remaining copy of \(a\). Define
\[
      F_0=w+a,\qquad F_d=d+R(d)\quad(d\in D\setminus\{0\}).
\]
Here \(F_0\ne a\). Choose a bijection \(d\mapsto t_d\) from \(D\) onto \(T\). The extra cells have projected outputs \(a\) and \(d+t_d\) for \(d\in D\). We will require them all distinct.

**A sufficient condition for lifting.** Form a directed graph on \(D\). From \(i\) put an arrow to \(d\) if \(F_i=d+t_d\), and an arrow to 0 if \(F_i=a\). Otherwise put no arrow. If this graph is acyclic, the assignment can be lifted.

To verify this assertion, first take arbitrary lifts, using every actual label and position once. Give each non-anchor extra cell \(d\) a binary choice to interchange the two position lifts at \(d\). Give the anchor a binary choice to interchange the two label lifts at \(a\). Each choice toggles its own output by \(m\) and toggles one other output. The choice at position 0 toggles the anchor. The other choices toggle residual outputs \(F_i\), with the anchor's choice represented by index 0. In the graph before identifying the cell at 0 and the anchor, there is a fixed arrow from that cell to the anchor. The other arrows point to the extra output that could collide with the toggled residual output. Contracting the fixed arrow gives the displayed graph. A directed cycle before contraction would give a closed directed walk after contraction, including a loop if necessary.

Process the uncontracted graph in topological order. Each extra cell has at most one possible residual collision, since the residual outputs are distinct in \(Q\). When its turn comes, any other choice affecting this comparison has already been made. Its own choice separates the two lifts if necessary. A self-loop would invalidate this step and is excluded. No two extra cells can collide, and no two residual cells can collide. This proves the lifting assertion even if the same residual cell is affected by two switches.

**One extra position.** Take \(D=\{0\}\). For \(m\ge4\) there are at least three distinct projected labels. With \(S=\sum X\) in \(Q\), choose \(T=\{y\}\) avoiding \(a\) and \(2a-S\). The sole forbidden loop is \(w+a=y\). The unique unused projected residual output is \(g=a+y-S\), by summing the labels, positions and outputs. Replace every residual position \(u\) by \(g-u-R(u)\), retaining its label. The new positions are again all nonzero residues, and the new outputs \(g-u\) are distinct. If \(w=y-a\), the new position of the mate is \(g-y=a-S\ne y-a\). This removes the loop. For \(m<4\) the only primes with \(1\le r<m\) are 5 and 7, and Section 8 applies.

**Separated choices for \(r\ge2\).** Suppose \(\lceil(m+r)/2\rceil>r(r(r-1)+1)\). We can select \(T\) so that the \(r+1\) translates \(z+D\), \(z\in\{a\}\cup T\), are pairwise disjoint. Indeed, each previously chosen \(z\) excludes at most \(|D-D|\le r(r-1)+1\) choices from the support of \(X\). Then all extra outputs are distinct whatever the bijection.

Before choosing the bijection, each \(F_i\) determines at most one possible arrow. It is either fixed, when \(F_i=a\), or requests one specified label at its target. The possible directed cycles are vertex-disjoint and every cycle has at least one request, since \(F_0\ne a\). With fewer than \(r\) cycles, a uniformly random bijection realizes a cycle with probability at most the number of cycles divided by \(r\). With \(r\) cycles all are loops, each forbidding one label at its own vertex. For nonzero \(d\) a loop requests \(R(d)\), and these requests are distinct because one copy of each label in \(T\) has already been set aside. For \(r\ge3\) at least two forbidden labels differ, so a permutation avoiding all the forbidden cells exists by Hall's marriage theorem. Any proper nonempty subset of rows has at least \(r-1\) allowed labels in its union, and the full set has \(r\).

The only outstanding loop case has \(D=\{0,b\}\), \(T=\{s,y\}\) and both loops requesting \(s\). Thus \(R(b)=s\). Keep the residual assignment. Make \(s\) the anchor, put \(y\) at 0 and \(a\) at \(b\). Now both tracked residual outputs are \(s+b\), which is different from all the extra outputs by disjointness of the three translates. There are no arrows.

### 9A.1. A linear range by avoiding cycles in a random permutation

It remains to cover \(m\ge2^{20}\), \(80\le r\le m/128\), since the separated construction works for \(2\le r<80\). Set
\[
 q=\begin{cases}24&80\le r<512,\\16&r\ge512,\end{cases}
 \qquad L=\lfloor r/q\rfloor.
\]
We first choose \(T\) with \(a\notin T+D\) and
\[
              \max_c |\{(x,d)\in T\times D:x+d=c\}|\le L. \tag{5}
\]
The support of \(X\) outside \(a-D\) has size \(s\ge(m-r)/2\). Select a uniform \(r\)-subset of this support. For any \(c\), at most \(r\) candidates belong to \(c-D\). With \(h=L+1\), the probability that (5) fails somewhere is bounded by
\[
 m\binom rh(r/s)^h\le m\left(\frac{2e q r}{m-r}\right)^h.
\]
Here a particular \(h\)-set is included with probability at most \((r/s)^h\). The right side decreases with \(m\) for fixed \(r\). For \(80\le r\le143\), use \(m=2^{20}\), \(2eq<132\), base less than \(1/50\) and \(h\ge4\). For \(144\le r\le511\) use base less than \(1/15\) and \(h\ge7\). For \(r\ge512\), use \(m=128r\), base less than \(7/10\), and \(r<16h\). The bound is at most \(2048h(7/10)^h<1\) for \(h\ge33\). Thus \(T\) exists. Fix it and any residual assignment as above.

Choose a uniform bijection \(D\to T\). A bad event specifies a partial bijection on \(j\) columns and has probability \(1/(r)_j\), with \((r)_j=r(r-1)\cdots(r-j+1)\). Use two types of bad events.

1. Two different columns receive labels making their extra outputs equal. Each fixed column or fixed label belongs to at most \(r(L-1)\) such events, by (5). The anchor cannot clash with an extra output by the choice of support.
2. A simple directed cycle is realized. At vertex \(i\) the possible arrows requesting a label are given by representations \(F_i=d+x\), at most \(L\) choices. For a given target the request is unique. At most one vertex has a fixed arrow, since the values \(F_d\) with \(d\ne0\) are pairwise distinct and \(F_0\ne a\). It points to vertex 0. A cycle gives an event on its \(j\) requested columns. Ignore inconsistent requests.

For clarity, the counts of cycle events using a given resource are as follows.

* For a cycle of \(j\) requested arrows without a fixed arrow, a specified column belongs to at most \(L^{j-1}\) possibilities. Start at this vertex and the last arrow is forced. For a specified label \(x\) there are at most two ordinary loops, since the residual labels at nonzero vertices contain \(x\) at most once, and there is also vertex 0. When \(j\ge2\) there are at most \(r L^{j-2}\) cycles using this label. Choose the source of its arrow in at most \(r\) ways. The label determines the target and the closing arrow is forced.
* A cycle including the fixed arrow consists of that arrow and a path of \(j\ge1\) requested arrows from 0 to its source. There are at most \(L^{j-1}\) such paths in total.

Join two events if they mention a common column or label. Give an event of size \(j\) weight \(x_j=2^j/(r)_j\). We use \(x_j\le(2/r)(6/r)^{j-1}\). Indeed the geometric mean of the largest \(j-1\) factors in \((r-1)!\) is at least \(((r-1)!)^{1/(r-1)}\ge r/e\), by integrating \(\log t\) from 1 to \(r\) and subtracting \(\log r\). For \(j=1\) the bound is immediate.

Summing the above counts times their weights for one column **plus** one label gives an upper bound
\[
 W \le \frac{8(L-1)}{r-1}+\frac4r+\frac{18}{r(1-6L/r)}.
\]
The collision events use \(x_2=4/(r(r-1))\). For the cycle terms the ordinary column count contributes \(2/[r(1-6L/r)]\), the ordinary label count contributes \(4/r+12/[r(1-6L/r)]\), and the paths with the fixed arrow contribute at most \(4/[r(1-6L/r)]\). Since \(8(L-1)/(r-1)\le8/q-7/r\), both ranges give \(W/(1-2/r)<2/3<\log 2\). Thus for each size-\(j\) event the product of \(1-x_{j'}\) over neighbors exceeds \(2^{-j}\), by \(-\log(1-u)\le u/(1-u)\). Multiplication by \(x_j\) dominates the event probability.

Here is the conditioning argument to justify using these products. Given avoidance of any collection of nonneighbors, the conditional probability of a prescribed partial bijection is at most \(1/(r)_j\). From a permutation realizing it and avoiding the collection, change its specified \(j\) values to any ordered list of \(j\) different labels. Extend the map on the old labels to a permutation of all labels by closing its directed paths and fixing unused labels. Outside the specified columns, any changed value now belongs to the old specified label set, so it cannot create a nonneighbor event. This construction is injective in the original permutation and new ordered list, since that list can be read off and the fixed extension inverted. This proves the conditional bound.

For completeness, induct on the size of the conditioning collection to bound the probability of each event, given avoidance of any other events, by its weight. First condition on avoidance of nonneighbors. Adding avoidance of the neighbors costs at most the inverse of their product of \(1-x_{j'}\), by revealing the neighbors one by one and using the inductive bounds for smaller collections. If there are no neighbors use the preceding injection directly. The same induction gives positivity of the conditioning probabilities, since every weight is less than one. Therefore a permutation avoiding all bad events exists. It gives distinct extra outputs and an acyclic graph, as required.

[check_lift.py](check_lift.py) checks the arithmetic bounds using rational numbers. It also constructed and checked 1,980 lifted assignments in cyclic groups, including 68 uses of the reflection for one extra position and four changes of anchor for two extra positions. These tests illustrate the lifting procedure. The counting proof establishes the infinite range.



### 9A.2. When the projected positions have gaps

The method extends to sparse double fibers without requiring a full quotient. Let two \(k\)-sets in a cyclic group project by a homomorphism with kernel of order two. Suppose the projected positions have \(s\) distinct values, \(r=k-s\) of them doubled. Suppose the projected labels have at least one double, as otherwise Section 4 applies for \(r>0\). A lifting exists in either of the ranges
\[
\begin{array}{ll}
 r\ge3,\quad \lceil k/2\rceil>r(r(r-1)+1),\\
 r\ge3,\quad s\ge2^{20},\quad r\le s/128 .
\end{array}
\]
For \(r=1\) and \(k\ge3\), Section 9.1 applies if a projected label repeats, as a fiber has size two. If no label repeats, interchange the roles in Section 4. The size condition is essential for this auxiliary assertion. In \(\mathbb Z/4\) take positions and labels both \(\{0,2\}\) and project modulo 2. Both bijections give a repeated sum. This exception cannot occur for the prime block of size two in Section 5, where \(1+t\ne0\bmod p\). Section 9A.3 gives a further test for \(r=2\).

Use additive notation again. Take the same doubled label \(a\), and \(r\) other distinct labels \(T\) in the quotient. Remove one copy of \(a\) and one of each member of \(T\). Put the remaining \(s-1\) labels on the \(s\) available residues with distinct outputs by Section 3. Let \(h\) be the resulting hole, which we can no longer prescribe. Place the extra \(a\) there. Write \(D\) for the set of \(r\) doubled positions, and put one extra \(t_d\) at each \(d\in D\). Their outputs must be distinct and avoid \(h+a\).

If \(h\in D\), translate by \(-h\) and use the contracted graph of Section 9A. If \(h\notin D\), use \(D\) together with one more vertex \(*\) for the anchor. Its tracked output is \(F_*=w+a\), where \(w\ne h\) is the position of the residual copy of \(a\). All \(F_d=d+R(d)\) are defined on \(D\). Draw an arrow from \(i\) to \(d\) when \(F_i=d+t_d\), and to \(*\) when \(F_i=h+a\). There is at most one fixed arrow to \(*\), and its source is in \(D\). The same topological lifting proof applies. In both graphs, a request with output \(h+a\) is forbidden outright and can be removed from the list of possible arrows.

**Separated translates.** For the first range choose \(T\) with all the translates by \(D\) separated, as in Section 9A. If \(h\in D\) the earlier argument already works. Otherwise there is at most one forbidden placement from equality with \(h+a\), say label \(x\) at column \(d_0\). Each vertex has at most one possible outgoing arrow. Discard cycles with inconsistent requests. For each remaining possible cycle choose one of its requests to forbid, avoiding a request for \(x\) if possible. The cycles are vertex-disjoint, so these choices forbid at most one entry per column. Any cycle with two or more requests admits a choice other than \(x\), since its requests use distinct labels.

Together with the possible forbidden placement at \(d_0\), this excludes at most two entries per column, and at most one except at \(d_0\). As \(r\ge3\), every proper subset of columns satisfies Hall's condition. A single column has at least \(r-2\) choices and any subset of at least two columns has at least \(r-1\) choices in its union. If one label is excluded in every column by cycle requests alone, there would be \(r\) cycles with one request each. At least \(r-1\) would be ordinary loops, whose requested labels \(R(d)\) are distinct since \(T\) has one copy set aside. This is impossible. Thus only \(x\) can be excluded everywhere. At most one ordinary loop and one cycle through the fixed arrow can force that label. Together with \(d_0\) this suffices for all \(r\ge4\).

For \(r=3\) the sole remaining situation has one loop at \(b\) requesting \(x\), one cycle using the fixed arrow from \(c\) to \(*\) and requesting \(x\) at \(c\), and the forbidden placement at \(d_0\). These are three different columns. We have \(R(b)=x\) and \(F_c=h+a=d_0+x\). Make \(x\) the anchor at \(h\) and replace it in \(T\) by \(a\), keeping the residual assignment. Now \(F_*=F_b=b+x\) and \(F_c=d_0+x\) cannot be extra outputs by separation and \(h\notin D\). Only \(d_0\) can have an outgoing arrow. Avoid its possible loop and the one possible placement clashing with \(h+x\). At most two forbidden entries cannot block all six permutations.

**Linear range.** For \(3\le r<80\) use separation. Otherwise keep \(q,L\) from Section 9A.1. Choose \(T\) from the projected support other than \(a\), of size \(S\ge s/2\). We can enforce the multiplicity bound (5) for \(T+D\) even when the ambient quotient is arbitrarily large. In a uniform ordered sample of \(r\) labels, fix a sample index and \(d\in D\), and condition on that label \(x\). There are at most \(r-1\) other candidate labels in \(x+d-D\). Each specified set of \(L\) others is included with probability at most \(((r-1)/(S-1))^L\le(2r/s)^L\). The union bound over the \(r^2\) sampled cells is at most
\[
 r^2\binom{r-1}{L}(2r/s)^L
   \le r^2\left(\frac{2e q r}{s}(1+1/L)\right)^L.
\]
For \(80\le r\le143\), \(144\le r\le511\), and \(512\le r\le1023\), the respective bases are below \(1/40,1/13,1/10\), with \(L\ge3,6,32\). In each case the bound is below one. For \(r\ge1024\) the base is below \(7/10\), and \(256(L+1)^2(7/10)^L<1\) for \(L\ge64\). Hence choose such a \(T\) before assigning the residual labels.

Apply Section 9A.1 to the resulting graph. The counts there are unchanged. If the anchor is a separate vertex, every cycle through it must use the single fixed arrow, so it gives the same path count. Ordinary loops now request any given label at most once. Add bad events of size one forbidding \(d+t_d=h+a\). There is at most one such event per column and at most one per label, adding \(4/r\) to \(W\). The numerical bound still holds, since
\[
 \frac{8/q+1/r+18/(r(1-6/q))}{1-2/r}
 <\frac23
\]
at \((q,r)=(24,80),(16,512)\), and the bound decreases with \(r\) for fixed \(q\). This proves the two claimed ranges.

### 9A.3. Two double fibers and a choice of anchor

Here is a further restriction for the case \(r=2\) in Section 9A.2. Assume \(k\ge45\). Write \(D=\{d,e\}\), \(\Delta=D-D\). Suppose two doubled label residues \(a,b\) have difference \(\delta=b-a\) satisfying
\[
                    \delta\notin\Delta,\qquad 2\delta\notin\Delta .
\]
Then there is a matching.

Choose another label residue \(y\) outside the four translates of \(\Delta\) by \(a,b,2a-b,2b-a\). This excludes at most 12 residues out of at least \(\lceil k/2\rceil\). The translates of \(D\) by \(a,b,y\) are disjoint. Set aside one lift of each of these three labels and make the residual assignment as before. If the hole \(h\) is in \(D\), the separated argument of Section 9A applies after translation, including its change of anchor. Suppose \(h\notin D\).

One of \(a,b\) can serve as anchor without any clash between its output and the two other translates of \(D\). Otherwise \(h+a=t+d'\) and \(h+b=u+e'\) for \(t\in\{b,y\}\), \(u\in\{a,y\}\) and \(d',e'\in D\). Subtracting gives one of \(2\delta,2b-a-y,y+b-2a,\delta\) in \(\Delta\), all excluded. Relabel the chosen anchor as \(a\).

Only the cycles from Section 9A.2 can now obstruct the two permutations. If both are obstructed, at least two vertex-disjoint cycles are needed because a specified request fixes a permutation of two labels. Each cycle therefore has just one request. To forbid both permutations they must request the same label \(x\) in different columns. Two ordinary loops cannot do so. Thus, after renaming the columns, one loop has \(R(d)=x\) and the other cycle uses the fixed arrow \(F_e=h+a\) to the anchor. Change the anchor to \(x\), using its mate at \(d\), and assign the two remaining extra labels to \(D\). The tracked outputs at the new anchor and \(d\) both equal \(d+x\), which cannot be an extra output by separation and \(h\notin D\). The other tracked output \(h+a\) cannot be an extra output either, by the original choice of anchor and \(h\notin D\). Avoid the at most one placement that clashes with \(h+x\). No arrow remains.

For a fixed \(a\), at most eight choices of \(b\) violate one of the difference conditions. Indeed \(|\Delta|\le3\), doubling has fibers of size at most two, and the two forbidden sets of differences both contain zero. Consequently if one side has exactly two double fibers in a failed projection, the other has at most eight. For \(k\ge913\) even three through eight are ruled out by Section 9A.2 with sides reversed, since \(8(8\cdot7+1)=456<\lceil k/2\rceil\). Thus both counts must be two. If the two nonzero differences are not equal up to sign, applying the displayed test in both directions shows that they generate a subgroup of order at most five. Indeed, each double is zero or the other difference up to sign. If a double is zero the subgroup has exponent dividing four. Otherwise substitution gives a relation of order three or five and one difference generates both.

## 9B. An effective bound for large primes

Here is a separate switching argument for (3). In particular it proves (3) when **\(n\ge 16384\) and \(p\ge256n\)**. More generally the proof works for \(n\ge4096\) under the numerical condition
\[
             2/\sqrt n+1/n+4n/p\ \le\ 9/256 . \tag{6}
\]
The constants were chosen for a short proof.

Form the \(n\)-by-\(n\) array with entries \(x b\) for \(x\in X\), \(b\in[n]\). Call the entries colors. Every row and column is injective. We first show that at most \(3n^2/16\) cells can have colors in any given set of at most \(n\) colors.

For \(t\in\mathbb F_p^\times\) let \(r(t)\) count pairs \(i,j\in[n]\) with \(i=tj\) in the field. When \(r(t)>0\) choose a representation \(t=a/b\) with positive coprime \(a,b\le n\), and set \(u=\max(a,b)\). Each solution has \(bi-aj\) a multiple of \(p\) in an interval of length at most \(2un\). On each integer line the lattice step has a coordinate of magnitude \(u\). Therefore
\[
 r(t)\le(1+2un/p)(1+n/u)\le 1+n/u+4n^2/p.
\]
At most \(j^2\) different ratios have chosen height at most \(j\). In a list of at most \(n\) distinct ratios of positive count sorted by height, the \(i\)-th height is at least \(\sqrt i\). Their sum of reciprocal heights is at most \(2\sqrt n\).

Let \(f(c)\) count occurrences of color \(c\) in the array. For each fixed \(x\), the ratios \(x'/x\) are distinct, so
\[
 \sum_c f(c)^2=\sum_{x,x'\in X}r(x'/x)
    \le n\big(n+2n^{3/2}+4n^3/p\big).
\]
Cauchy–Schwarz and (6) give the claimed bound on the number of cells.

By Section 3 there is a permutation of the columns whose diagonal colors are all distinct except possibly for one repeated pair. In the latter case number the matched pairs so that one occurrence is at index 0. Let \(C\) be the set of all diagonal colors. Call a cell fresh if its color is outside \(C\). Call an index heavy if the number of nonfresh cells in its row plus the number in its column exceeds \(4n/5\), counting the intersection twice. There are at most \(15n/32\) heavy indices by the bound just proved.

Forbid the repeated color and all diagonal colors of heavy indices, at most \(15n/32+1\) colors. Choose distinct indices \(0,i,j\) so the three cells
\[
                       (0,i),\quad (i,j),\quad (j,0)
\]
have distinct colors outside this forbidden set. Write \(x_i,b_i\) for the label and position currently matched at \(i\). Among the more than \(n/2\) allowable choices of \(i\) for the first cell, choose one such that \(x_i/b_0\) occurs at most twice among the \(n\) ratios \(x_j/b_j\). This is possible since \(x_i/b_0\) are distinct as \(i\) varies. Then row \(i\) and column 0 exclude at most \(2(15n/32+1)\) choices of \(j\) for forbidden colors. Equality with the first cell excludes at most two more by injectivity. Equality between \((i,j)\) and \((j,0)\) excludes at most two by our choice of \(i\). Even after excluding \(0,i\) a choice remains.

Plan to cycle these three columns as indicated. Up to three other diagonal cells might still have one of the three planned colors. Their indices are light since those colors were allowed, and each such color occurs on the old diagonal only once. For each such index \(u\) we can use a disjoint three-cycle
\[
                    (u,z),\quad (z,t),\quad (t,u)
\]
with all entries fresh, mutually different, and avoiding all planned new colors so far.

Indeed, the set of \(z\) giving a fresh first cell and the set of \(t\) giving a fresh third cell have product of sizes at least \(n^2/5\). If their complementary sizes are \(a,b\) this follows from \(a+b\le4n/5\). Excluding nonfresh middle cells leaves at least \(n^2/80\) pairs. Reserve the three initial indices, all the other owners of the planned colors, and previous helpers, at most ten indices including \(u\). Avoiding these indices in either coordinate and avoiding \(z=t\) eliminates at most \(21n\) pairs. At most nine colors have been planned so far. Avoiding those in any of the three cells costs at most \(27n\) pairs by row and column injectivity. Each of the three possible equalities within the cycle eliminates at most \(n\) pairs by fixing one of its coordinates. Since \(n^2/80>51n\), this proves the claim.

Now perform all the disjoint cycles. The unchanged diagonal is injective because the entry at 0 was removed. All owners of the three initial new colors have been removed, and the other new colors are fresh. This proves (3) under (6).

## 10. Half-size permanents and exact integer certificates

### 10.1. Three weights

Put \(m=\lfloor k/2\rfloor\). Give \(m\) positions weight 2 (the plus group \(U\)), \(m\) weight 0 (the minus group \(V\)), and the one remaining position \(z\), if any, weight 1 (neutral). Write \(+\), \(-\), \(0\) for these weights. Read the word in the order \(\tau(0),\ldots,\tau(k-1)\) on the right of (1).

Subtracting 1 from all shifted indices to describe coincidences, the displacement is \(+1,-1,0\) respectively. In an injective displacement list, a plus cannot precede a neutral by one place, a neutral cannot precede a minus by one place, and a plus cannot precede a minus by two places. Every descent from plus to minus at consecutive indices swaps those two indices. Removing these disjoint adjacent swaps leaves a prefix of minuses and a suffix of pluses, separated by the swaps and possibly a neutral. More explicitly, after the first non-minus, a minus must immediately follow a plus. Otherwise tracing back along consecutive minuses reaches either a neutral followed by minus, or a plus followed by two minuses. Both are forbidden. After the last non-plus the remaining signs are pluses, and any plus outside this suffix must immediately precede a minus by the reversed argument. Thus all surviving words are
\[
  -^a (+-)^i\ 0^{\,k\bmod2}\ (+-)^{m-a-i} +^a,\qquad
  0\le a\le m .
\]
For odd \(k\) take \(0\le i\le m-a\). For even \(k\) the neutral is absent, so keep just \(i=m-a\). These words all work. With the original nonnegative weights, the sorted indices are
\[
 E_a=\{0,1,\ldots,k+1\}\setminus\{a,k+1-a\}.
\]
There are precisely \(m-a\) inversions, one per swap.

For a word let \(J_+,J_-\) be its two sets of indices, and \(j_0\) the neutral index when present. The contribution to column \(a\) of the row for this partition is
\[
   P_{J_+}(U)P_{J_-}(V)\,
   \begin{cases}z^{j_0}& k\text{ odd},\\1&k\text{ even}.\end{cases}
\]
Add the contributions of all words with the same \(a\). Denote the resulting matrix, with one row per chosen partition, by \(M\). Failure would imply
\[
    M d=0,\qquad d_a=(-1)^{m-a}D_x(E_a).
\]
But \(d_0=(-1)^m(\prod_i x_i)\Delta(x)\ne0\). Consequently **full column rank suffices for every set of distinct nonzero labels**. All permanents now have size at most \(\lfloor k/2\rfloor\).

For \(B=[k]\) the matrix has integer entries independent of \(p\). If a matching fails modulo \(p>k+1\), then \(p\) divides every maximal minor. The calculation takes two or more explicitly specified square minors, computes their integer determinants and removes factors at most \(k+1\) from their gcd. A residual 1 excludes every admissible prime, without testing the individual primes. The permutations chosen to form the minors are saved in [split_certificates](split_certificates). Randomness only selects which minors to try.

### 10.2. One variable position

We can test the whole family \(B_{k,t}\) without computing polynomial resultants. Expand each row as a polynomial in \(t\) and treat the different \(t^j d_a\) as *separate* unknowns. This enlarges the possible kernel, so a contradiction still proves the desired statement.

* For odd \(k\), always take \(t\) as the neutral position. There is one column per word with unknown \(t^{j_0}d_a\).
* For even \(k\), always include \(t\) in the plus group. Expand its permanent along that row. For each \(j\in J_+\) take one column with unknown \(t^j d_a\) and coefficient \(P_{J_+\setminus\{j\}}(U\setminus\{t\})P_{J_-}(V)\).

Use the word order of `patterns` in [split_matrix.py](split_matrix.py), increasing \(a\), then \(i\), then increasing \(j\) where applicable. In both constructions the column numbered 0 equals \((k-1)!\) times the column numbered \(h=m\) for odd \(k\) or \(h=2m-1\) for even \(k\), counting from zero. In the first column the exponent set on each fixed group is a translate by one of the exponent set in column \(h\). The program also checks this identity as an integer equality for every row. Delete column 0 and add its unknown times \((k-1)!\) to the unknown at \(h\). **The unknown originally at column 1 is untouched** for the sizes tested. It is \(t^2d_0\), nonzero for every admissible \(t\). Full column rank after the deletion therefore rules out failure. The widths after deletion are \((m+1)(m+2)/2-1\) for odd \(k\) and \(m(m+1)-1\) for even \(k\).

The orders in [uniform_certificates](uniform_certificates) are permutations of \(1,\ldots,k-1\). For odd \(k\) use the first \(m\) entries as \(U\), the remainder as \(V\). For even \(k\) the first \(m-1\) entries give the fixed part of \(U\), the remainder \(V\). In each file `tests` lists the zero-based row indices for each determinant.

### 10.3. Verification details

[split_matrix.py](split_matrix.py) directly expands a permanent along a column and memoizes subproblems. The faster [split_gmp.c](split_gmp.c) uses integer GMP arithmetic. For \(d\) points \(x_0,\ldots,x_{d-1}\), fix \(\epsilon_0=1\) and sum over the other signs. With \(|J|=d\) the formula is
\[
 2^{d-1}P_J(X)=\sum_{\epsilon}
       \left(\prod_i\epsilon_i\right)\prod_{j\in J}\sum_i\epsilon_i x_i^j .
\]
With \(|J|=d-1\), insert an additional factor \(\epsilon_b\) to obtain \(2^{d-1}P_J(X\setminus\{x_b\})\). In both formulas one could average over all signs because simultaneous negation preserves the summand. The expansion then requires every retained row to occur oddly and every omitted row evenly. The degree forces exactly one occurrence of each retained row. The C code checks each division by \(2^{d-1}\) for exactness.

The implementation shares products of the same factors across exponent lists. To accumulate the omitted-row formula for all \(b\), it combines sign masks in binary order. The difference of the sums of the two half-blocks gives the signed contribution for their distinguishing bit, while their sum goes to the next level. The Python programs choose partitions in batches with a common set of \(m+1\) or \(m\) points, so one such calculation serves many rows. The determinants are computed over the integers with FLINT in one thread.

[verify_split.py](verify_split.py) checks the words independently by recursive enumeration, rejecting exactly the collisions of the shifted indices. It verified the lists, signs and sorted indices for **all \(2\le k\le50\)** (3,274 valid words in total). It evaluated both sides directly for \(k=3,\ldots,8\), compared 161 rows from the two permanent algorithms through size 17, and checked substitution at two values of the variable position. These checks audit the implementation. The proof of the larger bounds uses the exact integer minors.

### 10.4. Exact bounds

For \(26\le k\le44\) the fixed-position determinants all gave stripped gcd 1. At \(k=43\) the two determinant bit lengths were 91,148 and 91,009. At \(k=44\) they were 101,917 and 100,710. For \(21\le k\le31\) the uniform calculation gave 1 except for \(23^5\) at \(k=21\), \(29^6\) at \(k=27\), and \(31^7\) at \(k=29\). Each exceptional prime is covered by Section 8. In fact \(p=k+2\) in each case, leaving just \(t=k\). The other uniform sizes through 20 were covered in Section 6. Thus any class of size at most 31 works when taken last. Section 9 already handles every instance with two or more classes. The one-class cases through \(n=44\) follow from the fixed-position tests in Sections 6 and 10.1.


## 11. Large sizes and the gap after Round 2

[Müyesser and Pokrovskiy, Theorem 1.4](https://arxiv.org/pdf/2204.09666) gives, for a sufficiently large square subarray of an abelian group table, a transversal except for two specified obstructions. In a cyclic group at large sizes only the common even subgroup coset obstruction is possible. Let \(M\ge4\) be a threshold for that statement.

Take a class of size \(k\ge M\) last and use Section 5. The multiplicative group of the prime field is cyclic. Were \(B_{k,t}\) a coset of a subgroup of even order \(k\), it would be the subgroup itself, because it contains \(1\). It contains \(2\) and \(k/2\), hence \(k\), forcing \(B_{k,t}=[k]\). But the sum of a nontrivial multiplicative subgroup in the field is zero by scaling it by a nonidentity member, whereas \(k(k+1)/2\ne0\pmod p\). This rules out the obstruction. The same observation for \(k=2\) follows from \(t\ne p-1\). In particular, the full cyclic even-order Snevily conjecture would suffice at every size.

By Section 9 a counterexample must have just one class, so \(n<M\). No overlap of the asymptotic theorem with the exact small-size bound has been established here.

**Historical bounds.** The following were the joint restrictions at the end of Round 2. Sections 17 and 24 supersede the numerical bounds.

* \(45\le n<M\), \(p>n+1\), \(p\equiv1\pmod8\), and \(X\) is a set of \(n\) distinct nonzero residues. The positions are exactly \([n]\).
* The ratios from \(X\) generate the same subgroup as \([n]\), of order divisible by 8. Under iterated squaring both sets first repeat at the same level, with at least two pairs on each side. Both must evade the sparse lifting ranges of Sections 9A.2 and 9A.3 and the permanent tests of Section 8.
* For \(p=2m+1\), \(n\) avoids \(m-1,m,m+1\) and the other ranges of Section 9A. For \(n\ge16384\) one must have \(p<256n\). More precisely (6) must fail whenever \(n\ge4096\).
* The integer \(P_1([n])\) must vanish modulo \(p\), and every maximal minor in the fixed-position test of Section 10 must vanish there. These are one-way tests. Singular matrices by themselves do not give counterexamples.

One approach suggested in Round 2 was to exploit the shape of the kernel vector in Section 10. The entries are complementary Vandermonde minors, so the full rank test loses information by allowing an arbitrary kernel vector. Another is to use the one-spare reflection to break directed cycles when the number of double fibers is too large for Section 9A.2. I have no reduction establishing a fundamental barrier.

## 12. Counterexample search and reproduction

### Round 1

The initial search checked **332,870** subsets of nonzero field elements across all admissible sizes for primes through 19. A deliberately stronger multiset version fails at \(p=7\), labels \(1,1,2,2\), positions \(1,2,3,4\). The positions \(1,2,4\) form a three-element subgroup. To keep their products distinct one must either multiply all three by \(1\) or all three by \(2\), since multiplication by \(2\) cycles them. Neither is possible. This is **not** an original counterexample. Its labels repeat, and the repair lemma explains why a failed projection with repetitions cannot certify failure upstairs. A seeded stress test constructed and checked 2,322 further orderings for random sets, intervals, reciprocal intervals and opposite pairs, with primes through 127. The stress test is not used as a universal proof.

Run the following from the attempt directory with ordinary Python, without optimization. The longer computations use a single Python process. The local environment used Python 3.12 and SymPy 1.14.0. The CUDA driver reported no available device in the session, so these are CPU checks.

```powershell
python -B explore.py sets 19
python -B explore.py multisets 13
python -B explore.py stress
python -B sieve.py 20
python -B verify_blocks.py
python -B resultants.py 20
python -B verify_uniform.py
python -B higher.py 21 24
python -B -u -c "import higher; higher.extra(25)"
```

Run the Lean check from the supplied reference repository, pointing to the file in the attempt directory.

```powershell
lake env lean -j1 E:\AI\open-math-hunter\attempts\Kourovka_20_100\Partial.lean
```

The declarations audited with `#print axioms` use only `propext`, `Classical.choice` and `Quot.sound`. No kernel-verified evaluation of the large integer sieves is claimed. The complete conjecture remains open in this work.

### Round 2

The Windows build used Python 3.12, the GMP headers and library from the gmpy2 wheel, and Clang from the supplied Lean toolchain. Run these from the attempt directory with Python assertions enabled. The package installation is needed only for a fresh copy without `localmath`.

```powershell
python -B -m pip install --target .\localmath --no-cache-dir --disable-pip-version-check --only-binary=:all: python-flint==0.9.0 gmpy2==2.3.2
.\build_split.ps1
python -B -u .\certify_split.py 26 43
python -B -u .\certify_split.py 44 44
python -B -u .\prove_uniform.py 21 31
python -B -u .\verify_split.py audit 26 44
python -B -u .\verify_split.py audit 21 31 --uniform
python -B -u .\check_lift.py
python -B -u .\check_extensions.py
```

The generator commands above combine ranges that were run in batches. [split_bounds.log](split_bounds.log) and [split_44.log](split_44.log) record the fixed-position runs. The uniform runs are in [uniform_bounds.log](uniform_bounds.log), [uniform_extra.log](uniform_extra.log) and [uniform_big.log](uniform_big.log). The first run called size 21 unresolved because the stripped gcd was \(23^5\). The later run retained the two minors and applied Section 8 to that prime. The program checks primality and the congruence before using this exception.

For a quick check of the saved Round 2 calculations, `python -B -u audit_round2.py 44` verifies all row orders and minor indices from the seeds, the recorded results and the Lean axiom logs. [round2_audit.log](round2_audit.log) also checked the then-current Round 2 file manifest. This check reads the determinant logs.

The following commands recompute the minors from the saved orders and row indices. For an independent implementation of the permanent calculation replace `replay` by `portable`, which uses the slower subset recurrence and does not load the GMP library through the C helper.

```powershell
python -B -u .\verify_split.py replay 26 44
python -B -u .\verify_split.py replay 21 31 --uniform
```

All the asserted exact minors were computed during certificate generation. I additionally ran the replay on fixed sizes 26–33 and uniform sizes 21–23. I also ran `python -B -u verify_split.py portable 21 21 --uniform` and `python -B -u verify_split.py portable 26 26`. The independent recurrence reproduced the stripped gcds \(23^5\) and 1, respectively, as recorded in [portable_round2.log](portable_round2.log). See [split_audit.log](split_audit.log) for the separate structure, identity, implementation and replay checks. [lift.log](lift.log) and [extensions_2.log](extensions_2.log) record the rational bounds and construction tests. In addition to the 1,980 lifts in Section 9A.1, the latter checked 400 lifts with gaps, including 10 designed to require changing the anchor, 160 more two-pair lifts including 40 changes of anchor, and 80 examples with three secondary switches in Section 9B. The script also checked the two difference restrictions of Section 9A.3 in cyclic quotients of orders 2 through 127. The switch examples use small arrays with directly checked incidence bounds. The tests do not establish the general theorems by sampling.

The Lean checks used the supplied reference repository as the working directory. Imported local objects were placed in the attempt directory.

```powershell
$here = 'E:\AI\open-math-hunter\attempts\Kourovka_20_100'
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
$env:LEAN_PATH = $here
lake env lean -j1 "$here\Shift.lean"
lake env lean -j1 "--root=$here" -o "$here\Partial.olean" "$here\Partial.lean"
lake env lean -j1 "--root=$here" "$here\Sections.lean"
lake env lean -j1 "--root=$here" "$here\OnePair.lean"
```

All four checks exited 0. The 23 printed axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`. Logs are [Partial.round2.log](Partial.round2.log), [Shift.lean.log](Shift.lean.log), [Sections.lean.log](Sections.lean.log) and [OnePair.lean.log](OnePair.lean.log). In particular `prime_reduction` retains its explicit `PrimeBlocks` hypothesis. The sharper equivalence in Section 9 is a paper deduction using the formalized one-pair construction.


## 13. A single middle minor (Round 3)

Let \(n\ge2\), \(m=\lfloor n/2\rfloor\) and \(t=n-m\). Both \(X\) and \(B\) are lists of \(n\) distinct nonzero elements of a field, indexed from 0. A matching is a bijection whose paired products are distinct. Write \(e_j\) for elementary symmetric functions and \(h_j\) for complete homogeneous symmetric functions, so
\[
 \prod_i(1+x_i Z)=\sum_j e_j(X)Z^j,\qquad
 \prod_i(1-x_i Z)^{-1}=\sum_{j\ge0}h_j(X)Z^j.
\]

**Theorem.** If there is no matching then
\[
 e_m(X)=e_t(X)=e_m(B)=e_t(B)=0. \tag{7}
\]
This is valid even in positive characteristic. In particular the test is polynomial-time in the block length for a given prime.

Here is a direct proof. Use \(D_X(e)\) from Section 7, with columns in the indicated order. For nonnegative integer lists \(u,v\), take the sum over independent permutations \(\sigma,\pi\) of
\[
 \operatorname{sgn}(\sigma)\operatorname{sgn}(\pi)
 \prod_i x_{\sigma(i)}^{u_i} b_{\pi(i)}^{v_i}
 \,\Delta((x_{\sigma(i)}b_{\pi(i)})_i).
\]
Expanding the last determinant with row \(i\) receiving exponent \(\tau(i)\) shows that this sum equals
\[
 \sum_\tau \operatorname{sgn}(\tau)
 D_X((\tau(i)+u_i)_i)\,D_B((\tau(i)+v_i)_i).
\]
Under failure it is zero. Set
\[
 u_i=i\bmod 2,\quad
 v_i=\lceil i/2\rceil +t\,{\bf1}_{i\text{ even}},\qquad
 \tau_0(i)=\lfloor i/2\rfloor+t\,{\bf1}_{i\text{ odd}} .
\]
In increasing order of \(\tau(i)\), all even indices must precede all odd ones. Otherwise a 1 followed by a 0 in the bit list duplicates an exponent of \(X\). Hence \(q=\tau_0^{-1}\tau\) preserves parity. The exponents on the \(B\) side are now \(t+(i+q(i))/2\). If these are distinct, the \(n\) midpoints are a permutation of \(0,\ldots,n-1\). Summing the elementary identity
\[
 (i-q(i))^2=2i^2+2q(i)^2-4((i+q(i))/2)^2
\]
over the integers forces \(q=\mathrm{id}\).

Thus there is exactly one possible term. Its \(B\) determinant is \((\prod b_i)^t\Delta(B)\ne0\). Its \(X\) determinant is, up to column order, the minor of \(0,\ldots,n\) omitting \(t\), equal to \(\Delta(X)e_m(X)\) by the appended-row calculation of Section 7.2. This proves the first equality. Exchange the sets and also invert both sets, using \(e_m(X^{-1})=e_t(X)/\prod x_i\), to obtain the rest.

[Middle.lean](Middle.lean) checks the double determinant expansion, the parity constraint, the midpoint argument, the unique surviving permutation and the matching from a nonzero minor. It also formalizes the minor identity for \(\prod_i(Z+x_i)\) and the matching criterion using its coefficient at \(t\). The inversion corollary here is on paper.

**Using powers.** In (3) one may test the two middle coefficients of \(B^q=(1^q,\ldots,n^q)\) whenever its entries are distinct modulo \(p\). If the powered labels repeat, Section 4 solves the original instance. Otherwise (7) applies to the powered lists. The choice \(q=2\) is always permitted for \(p>2n\).

## 14. A further identity forced by failure

This section works over the complex numbers with both sets in the group of \(N\)-th roots of unity. For (3), \(N=p-1\). The transport from field elements to roots preserves multiplication and equality. All coefficients below are evaluated **after** this transport unless a reduction modulo a prime is specified.

Write \(d=N-n>0\). The polynomial for \(X\) has no run of \(d\) zero coefficients by Section 7.2. Moreover \(e_{n-j}(X)=(\prod X)\overline{e_j(X)}\). If a matching fails, (7) lets us define
\[
 D=\min\{j>t:e_j(X)\ne0\},\qquad r=D-t.
\]
This exists since \(e_n(X)\ne0\). The zero interval \(n-D+1,\ldots,D-1\) has length \(2D-n-1<d\). In particular \(D\le N/2\) and
\[
 1\le r\le\min(m,\lfloor d/2\rfloor).
\]
When \(d=1\) this already contradicts failure.

### 14.1. A linear system

For any split \(B=U\sqcup V\), \(|U|=m,\ |V|=t\), use \(P(W)\) for the ordinary Vandermonde permanent. For a function \(f:B\to\mathbb C\) define
\[
 \begin{aligned}
 L_W(f)&=\sum_{b\in W} b^{|W|-1} f(b)P(W\setminus\{b\}),\\
 R_W(f)&=\sum_{b\in W}\Big(\prod_{c\in W\setminus\{b\}}c\Big)
                   f(b)P(W\setminus\{b\}).
 \end{aligned}
\]
These replace the last and first columns, respectively, by their entrywise products with \(f\). Failure implies, for \(f(b)=b^D\),
\[
       P(U)L_V(f)-R_U(f)P(V)=0 \qquad\text{for every such split}. \tag{8}
\]
No division by a permanent occurs.

To prove this, in (1) use the output exponent list \(0,\ldots,n-2,\ell\) with
\(\ell=n-1+h,\ h=D-m\ge1\), and weights 1 on \(U\), 0 on \(V\). The identity for this new list follows by exactly the same expansion, replacing every unshifted \(j\) by its listed exponent. Failure annihilates any determinant with these output powers. The first \(n-1\) bits must be nondecreasing. If the last bit is 0, the shifted \(X\) columns are \(0,\ldots,n-1\) omitting \(t-1\), followed by \(\ell\). If it is 1, omit \(t\) and append \(\ell+1\).

For clarity, let \(a_{j,L}\) be the coefficient of \(Z^j\) in the remainder of \(Z^L\) modulo \(\prod_{x\in X}(Z-x)\). We have
\[
 a_{j,n}=(-1)^{n-1-j}e_{n-j}(X),\qquad
 a_{j,L+1}=a_{j-1,L}+a_{n-1,L}a_{j,n}
\]
with \(a_{-1,L}=0\). Since \(e_m,\ldots,e_{D-1}\) vanish, iteration gives
\[
 a_{t-1,\ell}=a_{t,\ell+1}=a_{n-D,n}=(-1)^{D-1}e_D(X).
\]
The corresponding determinants are this common value times \(\Delta(X)\) and the signs \((-1)^m,(-1)^{m-1}\), respectively, from moving the appended column into the omitted place. The common value is nonzero. Removing the common factor \((\prod U)^{t-1}\) from the two sums over \(B\) leaves precisely (8). In the first term the exceptional power is \(t-1+D\) on \(V\). In the second term the powers on \(U\) are \(1,\ldots,m-1,D\).

**Consequence for rank.** Let \(K_B\) have the coefficients of (8) as rows, one column per element of \(B\). Its kernel always contains the constants by expansion of a permanent along a column. If it has rank \(n-1\), failure forces \(b^D\) constant on \(B\). Since there are \(n\) distinct roots and \(D\le n\), this requires \(D=n\) and \(B\) a coset of the \(n\)-th roots of unity. Also all interior coefficients of \(X\) vanish by reflection, so \(X\) is such a coset as well. For (3), \(B\) cannot be a coset since \(\sum_{i=1}^n i\ne0\bmod p\) before transport. Thus the rank condition alone suffices. Proving it for arbitrary distinct roots would even suffice for the cyclic even-order version of Snevily's conjecture, since the common odd-order coset case has the diagonal matching.

[rank_bridge.py](rank_bridge.py) found rank \(n-1\) for every subset of size at least two of every cyclic group of order 2 through 18. It uses one prime with an element of exact order \(N\) for each \(N\), so a nonzero minor certifies nonvanishing over the complex numbers as well. Multiplying all points by the same root scales the rows by a common nonzero factor. The script checks the translation orbit totals against binomial coefficients. This is evidence about the matrix, not a proof for arbitrary \(N\).

### 14.2. Alternating the rows of (8)

Define \(\mu_j=\sum_{b\in B}f(b)b^j/\prod_{c\ne b}(b-c)\). We will show
\[
 \begin{array}{rl}
 n=2m:&2\mu_{m-1}=0,\\
 n=2m+1:&e_1(B)\mu_{m-1}=0 .
 \end{array} \tag{9}
\]
For \(f(b)=b^D\) we have \(\mu_{m-1}=h_r(B)\). Indeed Lagrange interpolation identifies \(\sum b^k/\prod_{c\ne b}(b-c)\) with the top coefficient of the remainder of \(Z^k\) modulo the monic polynomial of \(B\). This is 0 for \(0\le k<n-1\), 1 at \(k=n-1\), and \(h_{k-n+1}(B)\) subsequently by the polynomial recurrence, or by partial fractions.

Order the elements of \(B\) in all possible ways, take the first \(m\) as \(U\) and the rest as \(V\). Multiply (8) by the ordering sign and by the monomial assigning extra powers \(0,\ldots,m-1\) to the slots of \(U\) and \(0,\ldots,t-1\) to those of \(V\), then sum. Equivalently each unordered split is weighted by its shuffle sign times \(\Delta(U)\Delta(V)\). Expand the permanents. Each term now has one **marked slot**, carrying \(f\). Write \(a\) for its exponent apart from \(f\). If two unmarked exponents coincide the alternation kills the term. The sum of all exponents apart from \(f\) is \(m(m-1)+t(t-1)\).

* In \(P(U)L_V(f)\) the marked slot has \(a\ge t-1\). All unmarked exponents are at most \(n-2\). Thus they fill \(0,\ldots,n-2\) and \(a=t-1\). The marked slot is first in \(V\).
* In \(R_U(f)P(V)\), \(a\le m-1\). For even \(n\) the same bound \(n-2\) applies to the unmarked exponents, giving \(a=m-1\). For odd \(n\) the bound is \(n-1\). The missing exponent in \(0,\ldots,n-1\) is then \(m+a\le n-2\). The maximum \(n-1=2m\) must come from adding the two powers \(m\) in \(V\). After using those, no unmarked exponent can be \(n-2\). Thus \(m+a=n-2\) and again \(a=m-1\). The marked slot is last in \(U\).

In each case there is exactly one assignment of powers on the remaining slots. In the first term the \(U\) powers sum in order to the evens starting at 0 and the remaining \(V\) powers to the odds starting at 1. In the second term it is the remaining \(U\) powers that give the odds and \(V\) the evens. Indeed these assignments give exactly the required sets, and they uniquely maximize the sum of squares of the added exponents within the two groups. Any inverted pair decreases that sum by twice the product of two positive differences.

Moving the marked slot to the front costs respectively \(m\) and \(m-1\) transpositions. Sorting the remaining lists in either term costs \(\binom m2\) inversions. Thus the minus in (8) makes the two contributions add. For a fixed marked element \(b\), division by the common Vandermonde gives, up to the same overall sign, denominator \(\prod_{c\ne b}(b-c)\). The missing \(n-2\) in the odd second term gives the additional factor \(e_1(B\setminus\{b\})\). Its numerator combines with the first as
\(b^m+b^{m-1}(e_1(B)-b)=b^{m-1}e_1(B)\).
This proves (9).

### 14.3. An adjacent coefficient for even sizes

For \(n=2m\ge4\) there is an integer \(c_m\), independent of the points, for which (8) implies
\[
             e_2(B)\mu_{m-2}=c_m\mu_m. \tag{10}
\]
Repeat the preceding alternation increasing the final extra power on \(V\) from \(m-1\) to \(m\). Unmarked exponents are at most \(n-1\), with one missing. By the total degree, the resulting minor on \(B\setminus\{b\}\) is its Vandermonde times \(e_{m-a}(B\setminus\{b\})\). In particular \(a\le m\). Here is why the coefficient of the \(a=m-2\) term is a unit.

If \(a<m-1\), the mark is in \(U\) and the missing exponent is \(m-1+a\le n-3\). Both \(n-1\) and \(n-2\) must occur. The former uses \(m+(m-1)\) in \(V\), and the latter must then use \((m-1)+(m-1)\) in \(U\). Now \(n-3\) is unavailable. Hence it is the missing exponent and \(a=m-2\), fixing the slot with this extra power in \(U\). The remaining \(U\) sums are the odd numbers starting at 1 through \(2m-5\), and the remaining \(V\) sums the evens through \(2m-4\), uniquely by the same squares argument. Empty lists are allowed here.

Thus the three possible marked powers contribute an integer combination of
\[
 e_2(B)\mu_{m-2}-e_1(B)\mu_{m-1}+\mu_m,\qquad
 e_1(B)\mu_{m-1}-\mu_m,\qquad \mu_m,
\]
with first coefficient \(1\) or \(-1\). These follow by removing \(b\) from the elementary symmetric functions. Equation (9) gives (10), with no need to know the value or even the nonvanishing of \(c_m\).


## 15. Exact interval bounds

### 15.1. Passing back to the field and to the complementary interval

Choose a generator \(g\) of \(\mathbb F_p^\times\) and a primitive complex \(N\)-th root \(\zeta\), and send \(g^a\) to \(\zeta^a\). For **every** \(q\) coprime to \(N\), any integral polynomial identity among the transported points reduces modulo \(p\) by \(\zeta\mapsto g^q\). Indeed \(p\nmid N\), and \(g^q\) has exact order \(N\), hence is a root of the reduction of \(\Phi_N\) by the factorization of \(Z^N-1\). This defines a ring map from \(\mathbb Z[\zeta]\). The same argument justifies the modular rank checks in Section 14.1.

For \(B=[n]\), \(e_1(B)\) after transport cannot vanish, because at \(q=1\) it reduces to \(n(n+1)/2\ne0\pmod p\). In the complex roots the complementary set is \(C=-[d]\) under the same transport, where \(d=p-1-n\). Indeed this is true in the prime field and \(g^{N/2}\) goes to \(-1\). For \(0\le j<N\),
\[
 h_j(B)=(-1)^j e_j(C)
\]
by multiplying the two products \(\prod(1-bZ)\) and \(\prod(1-cZ)\) to get \(1-Z^N\). Consequently, failure forces **one fixed index** \(1\le r\le\min(m,\lfloor d/2\rfloor)\) such that
\[
 e_r(1^q,2^q,\ldots,d^q)=0\pmod p
       \quad\text{for every }(q,p-1)=1 . \tag{11}
\]
The fixed index comes from \(X\) over the complex numbers. This avoids assuming reflection of the zero coefficients of an arbitrary polynomial over the finite field. In particular \(r=1\) is impossible since \(d(d+1)/2\not\equiv0\pmod p\).

There is a further exact test when \(d=2r\) and \(n\ge4\). Now \(n\) is even. Write \(E_i=e_i([d])\) in the transported roots. Since \(e_2(B)=e_1(C)^2-e_2(C)\), equation (10) gives
\[
 (E_1^2-E_2)E_{r-1}=c_m E_{r+1}.
\]
Here the signs from \(C=-[d]\) have canceled. Conjugating and using \(\overline{E_j}=E_{d-j}/E_d\), eliminate the same integer \(c_m\) by cross multiplication. Thus
\[
 (E_1^2-E_2)E_d^2 E_{r-1}^2
       -(E_{d-1}^2-E_{d-2}E_d)E_{r+1}^2=0 . \tag{12}
\]
There is no assumption about \(E_{r-1}\) or \(E_{r+1}\). In particular \(p\) divides the integer on the left evaluated using the ordinary positive integers \(1,\ldots,d\).

### 15.2. All sizes through 16,384

[central_gmp.c](central_gmp.c) and [central_sieve.py](central_sieve.py) maintain, over the integers, the coefficients of
\[
 A_n(Z)=\prod_{i=1}^n(1+iZ),\qquad B_n(Z)=\prod_{i=1}^n(1+i^2Z).
\]
For each \(n\) multiply by the next linear factor with the coefficient indices decreasing, retaining degrees up to 8,192 throughout. This is sufficient for every coefficient queried. Write \(a=[Z^m]A_n\). A failed instance requires \(p\mid a\).

* For \(n+1<p\le2n\), take the gcd of \(a\) with the product of all primes in this interval.
* For \(p>2n\), take the gcd of \(a\) with \([Z^{m+1}]A_n\) for odd \(n\), or with \([Z^m]B_n\) for even \(n\). The second choice uses squaring as in Section 13. Repeatedly divide out the gcd with the primorial of \(2n\) until coprime to it.

The [saved rows](central_candidates.txt) give \(n\), the bit length of \(a\), then the two residual integers in hexadecimal. All rows \(2\le n\le16384\) were computed. The last \(a\) has 121,672 bits. Exactly 3,689 rows have a nontrivial first residual. The second residual is 1 everywhere except \(n=46\), where it is 97. No upper bound on \(p\) was imposed.

[central_verify.py](central_verify.py) checks that the first residuals split completely into primes in the correct ranges, checks the one larger prime, and computes the coefficients for each surviving pair with modular polynomial products. In [central_witnesses.json](central_witnesses.json), a `middle` row specifies \(n,p\), the test name, \(q\), the index and a nonzero residue. A `complement` row specifies \(n,p\), the name, \(q=1\) and the maximum index through which all the coefficients in (11) are nonzero. The case of a zero maximum uses the empty range. All 4,108 pairs are covered.

| Reason for exclusion | Pairs |
|---|---:|
| Other middle coefficient at \(q=1\) | 636 |
| Middle coefficient at \(q=3\) | 41 |
| Middle coefficient at \(q=5\), including \((46,97)\) | 21 |
| Middle coefficient at \(q=7\) | 3 |
| Middle coefficient at \(q=11\) | 1 |
| Complementary interval at \(q=1\) | 3,406 |

[recheck_central.py](recheck_central.py) independently verified all the listed modular witnesses with reversed coefficient indexing, monic linear factors and a different product tree. It multiplied the recorded candidate primes back to both residuals in every row. It also recomputed complete integer rows without truncation for \(2\le n\le2048\). The larger integer gcds were computed in the original GMP run. A second full integer run was not performed.

The case \(n=1\) is immediate. Sections 2–4 and 9 therefore give the original assertion through 16,384, including groups of unbounded order.

### 15.3. All sizes with at most 2,048 holes

We can now assume \(n>16384\), hence \(p>16384\). Use the ordinary integer coefficients \(E_j=e_j(1,\ldots,d)\). For each \(1\le d\le2048\) and \(1\le j\le\lfloor d/2\rfloor\), test the possibility \(r=j\) in (11).

* For \(2j<d\), a bad prime divides \(\gcd(E_j,E_{d-j})\) by (11) with \(q=1,-1\) and the identity for inversion.
* For \(2j=d\), take the gcd of \(E_j\) with (12). This is valid in the present range since \(n>16384\).

Strip all prime factors at most 16,384 by repeated gcd with the primorial. The [centered check](center_holes.py) left 1 in all 1,024 cases. The [off-center check](offcenter.py) left 1 in all but six of 1,047,552 cases.

| \(d\) | \(j\) | Residual \(M\) | Last tested prime |
|---:|---:|---:|---:|
| 398 | 69 | 23719 | 13 |
| 504 | 212 | 32003 | 17 |
| 608 | 71 | 38177 | 17 |
| 1181 | 39 | 28771 | 13 |
| 1936 | 583 | 45763 | 17 |
| 1986 | 670 | 134789 | 17 |

For each such \(M\) start \(Q=2\). For successive odd primes \(q\), compute \(F_i=e_i(1^q,\ldots,d^q)\bmod M\). If \(\gcd(M,F_j,F_{d-j})=1\), multiply \(Q\) by \(q\). Indeed any remaining bad prime \(p\mid M\) must then satisfy \(q\mid p-1\), since otherwise both \(q\) and \(-q\) are allowed in (11). Thus \(Q\mid p-1\). In every row \(Q\ge M\) was reached, impossible since \(p\le M\). This argument does not require \(M\) to be prime.

As a separate check [short_complement.py](short_complement.py) used only (11) and the odd prime tests through \(d=320\), including the middle indices and without using (12). This checked 25,600 pairs with 11,355 additional modular polynomial computations. More generally the criterion (11) alone gives the unbounded range \(p>\max_{1\le j\le\lfloor d/2\rfloor} e_j(1,\ldots,d)\) for \(d\ge2\) by positivity.


## 16. A switching bound down to \(p-1\ge5n/2\)

**Theorem.** Problem (3) holds if \(n\ge16384\) and \(N=p-1\ge5n/2\). Combined with Section 15.2 this covers the indicated prime range for all \(n\).

### 16.1. Two incidence estimates

In the array of products \(xb\), \(x\in X,\ b\in[n]\), let \(T(F)\) count entries in a set \(F\) of forbidden colors. We need only
\[
 \begin{array}{ll}
 T(F)<0.444n^2 &(|F|\le n),\\
 T(F)<0.342n^2 &(|F|\le0.751n).
 \end{array} \tag{13}
\]
For \(N\ge40n\), the energy calculation in Section 9B bounds \(T(F)/n^2\) by \((2/\sqrt n+1/n+4n/p)^{1/2}<0.342\) in both cases.

Otherwise put \(a=n/N\), \(\rho=|F|/n\), and let \(L\) be the largest absolute sum of a nontrivial multiplicative character on \([n]\). Character orthogonality and Cauchy–Schwarz give
\[
 \frac{T(F)}{n^2}\le a\rho+
       \frac{L}{n}\sqrt{\rho(1-a)(1-a\rho)}. \tag{14}
\]
Indeed the principal character contributes \(n^2|F|/N\). For a subset of size \(w\), the sum of squares of its absolute character sums over nonprincipal characters is \(Nw-w^2\). Apply this to \(X\) and \(F\) after bounding the interval sum by \(L\).

Here are details of the character estimate with explicit constants. Let \(K=N/2\), \(H=\sum_{k=1}^K1/k\). Put \(\omega=\exp(2\pi i/p)\). For nonprincipal \(\chi\), the absolute value of \(\sum_{z\ne0}\chi(z)\omega^{kz}\) is \(\sqrt p\) for \(k\ne0\bmod p\). To see this, expand its squared modulus with the first variable \(u\) times the second. The inner sum over the second variable is \(p-1\) at \(u=1\) and \(-1\) otherwise, and \(\sum\chi=0\). Thus additive Fourier inversion and the interval geometric sum give
\[
 \frac{L}{\sqrt p}\le\frac2p\sum_{k=1}^K
   \frac{|\sin(\pi nk/p)|}{\sin(\pi k/p)}
 \le \frac2\pi\sum_{k=1}^K\frac{|\sin(\pi nk/p)|}{k}+\frac\pi{12}.
\]
For the second inequality use \(1/\sin y\le1/y+y/3\) for \(0<y\le\pi/2\), which follows from \(\sin y\ge y-y^3/6\) and \(y^2<3\).

For \(z=\omega^n\), the real part of \(\sum_{k=1}^K z^k/k\) is at least \(-1\). Indeed integrate \(z(1-(uz)^K)/(1-uz)\) from \(u=0\) to 1. The first term has real integral \(-\log|1-z|\ge-\log2\). The remainder in absolute value is at most \(1/((K+1)\sin(\pi n/p))\le1/n\), since \(|1-uz|\ge\sin(\pi n/p)\) on the segment and \(n<p/2\). The estimate \(-\log 2-1/n\ge-1\) here uses length at least 4. For any shorter interval one can bound \(L\) by its length directly. The latter modulus inequality follows by squaring, or by minimizing the distance to the segment. Hence \(\sum_{k\le K}\sin^2(\pi nk/p)/k\le(H+1)/2\). By Cauchy–Schwarz,
\[
 L/\sqrt p\le\sqrt{2H(H+1)}/\pi+\pi/12
      <0.46(\log(p/2)+1.5)+0.27 .
\]

For reproducibility, on each row \(\ell\le N/n\le u\) below put \(v=u+0.001\). We have \(p\le vn\). The bound for \(L/n\) is at most
\(\sqrt v(0.46(c+1.5)+0.27)/128\), since \(\log(8192v)<c\) and the bound after substitution decreases with \(n\ge16384\). In (14) bound the first term by \(\rho/\ell\), the radicand by \(\rho(1-1/u)(1-\rho/u)\), and use \(\rho=1\) or \(0.751\), respectively. The latter expression increases with \(\rho\) here.

| \(\ell\) | \(u\) | \(c\) | Upper bound at 1 | Upper bound at 0.751 |
|---:|---:|---:|---:|---:|
| 2.5 | 2.6 | 10 | .4432 | .3406 |
| 2.6 | 3 | 11 | .4390 | .3388 |
| 3 | 4 | 11 | .4039 | .3140 |
| 4 | 8 | 12 | .3753 | .2983 |
| 8 | 16 | 12 | .3149 | .2598 |
| 16 | 40 | 13 | .3969 | .3377 |

[check_core.py](check_core.py) verifies the two strict targets of (13) using rational inequalities, including the log bounds via positive partial sums for the exponential.

### 16.2. Finding indices whose old colors can be freed

Use Section 3 to get a permutation diagonal with one repeated pair at worst. If it is injective we are done. Otherwise index the rows and their assigned columns together, with index 0 one occurrence of the repeated color \(c_*\). Write \(C_{ij}=x_i b_j\). For forbidden colors \(F\), join distinct indices \(i,j\) by an undirected edge when **both** \(C_{ij},C_{ji}\) are outside \(F\). Repeatedly remove any vertex of current degree less than \(0.03n\). Let \(A(F)\) be the surviving set. It contains every vertex set inducing minimum degree at least \(0.03n\), since none of those vertices can be the first removed from that set.

If \(h\) vertices were removed, at most \(0.03nh\) edges touch the removed vertices, by counting each at its first deletion. There are \(hn-h(h+1)/2\) unordered pairs touching them, and each nonedge costs at least one forbidden cell. Thus
\[
 T(F)\ge hn-h(h+1)/2-0.03nh.
\]
Let \(F_1\) consist of the old diagonal colors and \(A_1=A(F_1)\). Fewer than \(0.75n\) vertices were removed, since for \(h/n\in[0.75,1]\) the last lower bound exceeds \(0.444n^2\). Use concavity and check the two endpoints. Put
\[
 F_2=\{c_*\}\cup\{C_{ii}:i\notin A_1\},\quad A_2=A(F_2),\qquad
 F_3=\{c_*\}\cup\{C_{ii}:i\notin A_2\}.
\]
Now \(|F_2|\le0.751n\). Applying the second bound of (13) and checking endpoints \(0.49,1\) gives \(|A_2|>0.51n\). We have \(A_1\subseteq A_2\) because \(F_2\subseteq F_1\).

**A local four-cycle.** For \(k=1,2\) and \(u\in A_k\), at most 63 other indices and 63 further colors can be forbidden and we can still cycle four columns on \(A_k\), through \(u\), avoiding all these restrictions and \(F_k\), with four distinct new colors. Delete the specified vertices and any edge with either orientation using a further forbidden color. By row and column injectivity the surviving minimum degree is at least \(b=0.03n-189\). From \(u\) count length-two walks \(u,z,w\) with \(w\ne u\), requiring distinct colors on the two steps both forwards and backwards. For each \(z\) at most two further ends \(w\) fail these color tests. There are at least \(b(b-3)>5n\) walks. Some \(w\) has at least six possible intermediates. Choose one \(z\), then another \(v\) so that the reversed walk \(w,v,u\) uses neither forward color of \(u,z,w\). At most four choices fail this by injectivity, and we can avoid \(z\) as well. This proves the claim.

### 16.3. Completing the switches

First plan a three-cycle \(0,i,j,0\) with distinct colors outside \(F_3\). As in Section 9B, among the more than \(n/2\) choices of \(i\ne0\) with \(C_{0i}\notin F_3\), take one for which \(x_i/b_0\) occurs at most twice among \(x_j/b_j\). For \(j\), at most \(2|F_3|+6<n\) choices are lost to forbidden colors, the three possible equalities or the two reserved indices.

Each planned color still held on the unchanged diagonal now has one owner in \(A_2\), since \(c_*\) was forbidden. Reserve these at most three indices. For each, plan a disjoint four-cycle by the local claim with \(k=2\), avoiding all other reserved or previously used indices and all colors planned so far. Reserve any new unchanged owners. They all belong to \(A_1\) because the new colors avoid \(F_2\). There are at most 12 such additional owners. Finally plan a disjoint four-cycle for each of these with \(k=1\), with the same exclusions. All the final new colors are absent on the old diagonal. At every stage the union of reserved and used indices and the number of planned colors are each at most \(3+3\cdot4+12\cdot4=63\). A new owner already on a planned cycle needs no action.

Performing these cycles gives a permutation. The remaining diagonal is injective since index 0 was changed. The planned colors are distinct and none has an unchanged owner. This proves the theorem. [check_core.py](check_core.py) also checked 92 smaller arrays with deliberately prescribed disjoint switches using all 63 indices, including all twelve final cycles. These examples check the bookkeeping, independently of the large-size argument.


### 16.4. A directed version at larger sizes

One can push the ratio closer to 1 by using directed cycles. Here are additional **effective** sufficient conditions. The large exponents in this table come from paying for all preceding repairs in a union bound.

| Lower bound on \(N/n\) | Lower bound on \(n\) | Levels \(h\) | Sample \(k\) | \(\delta\) | \(\gamma=\eta\) |
|---:|---:|---:|---:|---:|---:|
| \(2\) | \(2^{34}\) | 2 | 55 | .145 | .005 |
| \(3/2\) | \(2^{46}\) | 3 | 100 | .080 | .002 |
| \(5/4\) | \(2^{76}\) | 6 | 155 | .056 | .001 |
| \(10/9\) | \(2^{135}\) | 12 | 365 | .026 | .001 |

Write \(a_0\) for the reciprocal of the first entry in the row and \(n_0=2^w\) for the second entry. We can assume \(N<5n/2\) by Section 16.3. In particular \(p<3n\). For every \(F\) of at most \(n\) colors, all but at most \(\eta n\) rows have at most \(n|F|/N+\gamma n\) forbidden entries. Indeed, over **all** \(x\in\mathbb F_p^\times\), the sum of squared deviations of \(|xB\cap F|\) from \(n|F|/N\) is at most \(L^2|F|\) by Parseval on the multiplicative group, bounding the nonprincipal coefficients of the interval by \(L\). Apply the character estimate of Section 16.1 to the shorter of \([n]\) and its complement \(-[N-n]\). If this shorter length is below four, the trivial bound \(L\le3\) suffices. Thus
\[
 \frac{L}{n}\le \sqrt{\frac{3}{n_0}}
       \big(0.46(0.7w+2.5)+0.27\big)<\gamma\sqrt{\eta}.
\]
Here \(\log(3n_0/2)<0.7w+1\), and the bound with the logarithm decreases as \(n\) grows.

Put \(C=3\sum_{j=0}^h k^j\). Draw an arc \(i\to j\) when \(i\ne j\) and \(C_{ij}\notin F\). Call a vertex usable for \(F\) if, for every choice of at most \(C\) other forbidden vertices and at most \(C\) extra forbidden colors, it lies on a directed simple cycle of length 3 through \(k\) with distinct colors, avoiding both lists.

**Sampling claim.** No subset of unusable vertices has minimum internal outdegree at least \(\delta n\). Suppose there is one, of size \(M\ge\delta n\). Fix a pair of obstructing lists for each of its vertices. Independently sample \(k\) vertices from this subset, uniformly with replacement. Conditional on any one sampled vertex, its out-neighbor count among the other slots is binomial with success probability at least \(\delta\). The probability of any count below 2 is at most
\[
 k\big((1-\delta)^{k-1}+(k-1)\delta(1-\delta)^{k-2}\big).
\]
The following additional exclusions together cost at most
\[
             \frac{k^2(1+C)+k^3 C+k^4}{\delta n_0}.
\]
They are repeated vertices, a sampled vertex forbidden by another sampled vertex, a color of an ordered off-diagonal pair forbidden by a sampled vertex, and an equality of colors between two distinct ordered off-diagonal pairs other than reversals. For the third exclusion, condition on the list owner and, if needed, one endpoint. Even if the owner is an endpoint, at least one independent endpoint remains and at most \(C\) values fail by injectivity. For the fourth, one slot occurs in just one of the two pairs, so at most one value fails on conditioning on the rest.

The two displayed bounds sum to less than 1 in every row. In a successful sample take a longest directed simple path. Its last vertex has two or more outgoing neighbors, all on the path, hence one earlier than its immediate predecessor. Closing back to that neighbor gives a cycle of length at least three. It has no pair of reversed arcs, so all colors are distinct. It avoids the obstructing lists of all its vertices, a contradiction.

Start with \(A_0=\varnothing\) and \(z_0=1\). For \(j=1,\ldots,h\) take
\[
 F_j=\{c_*\}\cup\{C_{ii}:i\notin A_{j-1}\},\qquad
 A_j=\{\text{vertices usable for } F_j\},\qquad
 z_j=a_0 z_{j-1}+\gamma+\eta+\delta+3/n_0.
\]
Then at most \(z_j n\) vertices lie outside \(A_j\). Indeed \(|F_j|\le z_{j-1}n+1\) by induction. Except for the at most \(\eta n\) exceptional rows, the outdegree is at least \(n(1-a_0z_{j-1}-\gamma)-2\). If the assertion fails, take the unusable vertices minus the exceptional rows. Their internal outdegree is at least \(\delta n\), contradicting the claim.

In each row \(z_h<0.49\). So plan the initial three-cycle as in Section 16.3, avoiding the repeated color and all old colors of indices outside \(A_h\). Each additional owner is in \(A_h\) and can be freed by a cycle using colors outside \(F_h\), avoiding all previous and pending indices except itself and all planned colors. Continue down through the levels. Each cycle of length at most \(k\) creates at most \(k\) new owners, all at the next lower level, and level 1 creates none. The number of planned and reserved vertices combined is at most \(C\), as is the number of planned colors. This proves the four bounds. [directed_bounds.py](directed_bounds.py) checks the strict inequalities with rational arithmetic. The same proof gives an explicit threshold for any fixed \(a_0<1\) by first taking \(h\) with \(a_0^h<0.49\), then sufficiently small positive \(\gamma,\eta,\delta\), then large \(k\), and finally large \(n_0\).


## 17. The remaining problem and a stronger system of equations

### 17.1. Many split sizes and powers at once

Keep the hypotheses of Section 14. Set \(Y=\mu_N\setminus X\), where \(\mu_N\) here denotes the group of roots of unity. Define
\[
 Q(Z)=\prod_{x\in X}(1-xZ),\quad H(Z)=\prod_{y\in Y}(1-yZ),\quad
 A(Z)=Q_{\le n-D}(Z)\,H(Z)=1+\sum_{k=D}^{N-D} a_k Z^k . \tag{15}
\]
The subscript truncates the polynomial. The displayed shape follows from \(QH=1-Z^N\) and the gap of \(Q\). Both endpoints \(a_D,a_{N-D}\) are nonzero, the first by \(e_D(X)\ne0\) and the last by reflection. They may be the same endpoint.

**Claim.** For every
\[
 n-D+1\le s\le D-1,\qquad D\le k\le N-D,\qquad a_k\ne0,
\]
all the equations (8) hold with \(|U|=s,\ |V|=n-s\) and \(f(b)=b^k\).

To verify this let \(v=n-s\). For the remainders of Section 14.1, the generating function is
\[
 \sum_{L\ge0}a_{v-1,L}Z^L=Z^{v-1}Q_{\le s}(Z)/Q(Z).
\]
This follows from the order-\(n\) recurrence with denominator \(Q\) and the initial coefficients \({\bf1}_{L=v-1}\) through \(L=n-1\). The analogous series for \(a_{v,L}\) is \(Z^v Q_{\le s-1}/Q\). Both truncations equal \(Q_{\le n-D}\), and \(1/Q=H/(1-Z^N)\). Consequently
\(a_{v-1,v-1+k}=a_{v,v+k}=a_k\).
Use (1) with last exponent \(v-1+k\), which is at least \(n\) because \(k>s\). The same two words as in Section 14.1 leave (8) after removing the common nonzero factor \((-1)^s a_k\Delta(X)(\prod U)^{v-1}\).

For the interval \(B\), (9) now implies that **every nonzero coefficient** in the sum in (15) forces \(e_{k-t}([d])=0\) after transport. The endpoints alone give indices \(r\) and \(d-r-(n\bmod2)\). By reflection and reduction, (11) therefore also holds at \(r+1\) when \(n\) is odd.

**Gap restriction.** Put \(\epsilon=n\bmod2\). Necessarily
\[
 2(2r+\epsilon)\le d\qquad\text{or}\qquad
 2r+\epsilon=d\ \text{ and }X\text{ contains a full coset of the index-two subgroup}. \tag{16}
\]
Indeed write \(A=1+Z^D W\) with \(W\) of exact degree \(\nu=N-2D=d-2r-\epsilon\) and nonzero constant term. At each of the \(d\) points \(1/y\), \(y\in Y\), we have \(|W(1/y)|=1\). Thus
\[
 W(Z)Z^\nu\overline{W(1/\bar Z)}-Z^\nu
\]
has \(d\) distinct roots. If \(\nu>0\), its constant term is nonzero and its degree is at most \(2\nu\), giving \(d\le2\nu\). If \(\nu=0\), then \(D=N/2\), and \(1+a_D y^{-N/2}=0\) for every \(y\in Y\). Thus the missing points all have the same quadratic character. This proves (16).

[check_support.py](check_support.py) compared (15) with independent remainders in finite fields, including 149,876 coefficient comparisons for 5,236 reflected gaps in even orders through 18, and verified the determinant formula by 278 direct sums with varying split sizes and powers. The unit-circle argument in (16) is over \(\mathbb C\).

### 17.2. A purely integer sufficient condition

The following smaller target for a proof has no prime or group in its definition. It asks for one specified vector in a rational row space for each pair \(n,D\). We need only \(t+2\le D<n\), since \(r=1\) was excluded in Section 15 and \(D=n\) makes \(X\) a coset by reflection, covered by Section 9.3.

Use all split sizes \(s\) of Section 17.1, with \(v=n-s\). Give the \(U\) slots extra powers from a strictly increasing list \(I\) of \(s\) nonnegative integers and the \(V\) slots a similar list \(J\) of length \(v\). Impose just the degree condition
\[
 \sum I+\sum J+\binom{s}{2}+\binom{v}{2}
          =\binom{n-1}{2}+D-1 .
\]
Form a row by expanding (8) as in Section 14.2, moving the marked slot to the front and sorting the others, with signs. Drop all terms with repeated unmarked exponents. A column is the pair \((a,L)\) of the marked exponent and the increasing list of the others. The entries are signed integer counts. This construction uses no values of the points.

**Sufficient condition.** It suffices that the row span over \(\mathbb Q\) contain the unit vector at
\[
                    (D-1,(0,1,\ldots,n-2)). \tag{17}
\]
Indeed, take \(k=D\) in Section 17.1. Invert the points of \(B\), carrying \(f(b)=b^D\) along with each point, and interchange \(U,V\). This preserves the equations because inversion multiplies \(P(W)\) by \((\prod W)^{1-|W|}\) and interchanges \(L_W,R_W\) with the same factor. The split range is closed under interchange. At the new points \(z\in B^{-1}\) the tag is \(z^{-D}\). All the rows therefore vanish when evaluated as the corresponding signed alternants. But the marked column of (17) becomes the power \(-1\). The resulting determinant with powers \(-1,0,\ldots,n-2\) is a nonzero Vandermonde divided by \(\prod z\), a contradiction.

[span_bridge.py](span_bridge.py) computes the integer rows by recursion, testing exact rational rank before and after adjoining (17). For \(6\le n\le15\) it succeeded for 29 of the 30 eligible pairs. At \(n=7,D=6\) the ranks were 9 and 10, so this particular span condition actually fails there. The original conjecture at that size is covered independently. For \(n=15,D=14\) the matrix had 140 rows, 88 columns and rank 88. **I do not know whether (17) holds in the required large sizes.** A proof can also use extra relations from (15), or the fact that the rows before alternation are evaluated at a specific interval.


### 17.3. Remaining cases at the end of Round 3

**Historical scope.** Section 24 adds an explicit upper bound and further restrictions.

The following are **simultaneous necessary conditions** on a counterexample after reducing to (3). They are sufficient to specify the unsolved part of this attack. They do not assert that any such counterexample exists.

* We must have \(16385\le n<M\) with the unspecified \(M\) of Section 11, \(p\equiv1\bmod 8\), and
\[
                   n+2049\le N=p-1<5n/2 .
\]
  The extra ranges of Section 16.4 and the half-order cases of Sections 9A–9A.3 are excluded as well.
* The labels \(X\) are distinct and the positions are exactly \([n]\). Their ratio subgroups coincide and have order divisible by 8. The first squaring collapse occurs at the same level on both sides, with at least two doubled fibers on each side. All the earlier necessary permanent and minor conditions remain in force.
* The middle coefficients (7) vanish after transport and in the field. The index \(r\ge2\) must satisfy (11), (16) and the support condition of Section 17.1, as well as (12) when \(d=2r\). For odd \(n\) the additional index \(r+1\) is required in (11).
* The linear system (8) with the powers and splits of Section 17.1 must hold. In particular \(K_B\) has rank at most \(n-2\), and the row span in Section 17.2 must miss (17) for the corresponding \(D\).

In an original group counterexample there is just one finite generator class, and reduction at **every** prime divisor of its order must give a failed prime instance. Conversely a failed prime instance itself disproves the original assertion in the additive group of the field. There is no established fundamental barrier. The outstanding question is whether the above conditions can all hold in a failed matching. Neither an example nor their general incompatibility has been proved here.


### 17.4. Round 3 reproduction and verification boundaries

Run the following in PowerShell in the attempt directory with assertions enabled. The two Python packages and the local toolchain are as in Section 12. The main integer sieve uses one native thread and the polynomial and matrix scripts set FLINT to one thread. No GPU is required.

```powershell
.\build_central.ps1
python -B -u .\central_sieve.py 16384 .\central_candidates.txt
python -B -u .\central_verify.py 16384 .\central_candidates.txt .\central_witnesses.json
python -B -u .\recheck_central.py 2048
python -B -u .\short_complement.py 320
python -B -u .\offcenter.py 2048
python -B -u .\center_holes.py 2048
python -B -u .\check_bridge.py
python -B -u .\check_support.py
python -B -u .\rank_bridge.py 18
python -B -u .\span_bridge.py 15
python -B -u .\check_core.py
python -B -u .\directed_bounds.py
python -B -u .\audit_round2.py 44
python -B -u .\audit_round3.py
```

The native sieve and the modular generator overwrite the saved candidate and witness files when rerun. The independent verification script reads both. To inspect the results without regenerating them, see [central_sieve.log](central_sieve.log), [central_verify.log](central_verify.log), [recheck_central.log](recheck_central.log), [short_complement.log](short_complement.log), [offcenter.log](offcenter.log) and [center_holes.log](center_holes.log). The separate checks are in [check_bridge.log](check_bridge.log), [check_support.log](check_support.log), [rank_bridge.log](rank_bridge.log), [span_bridge.log](span_bridge.log), [check_core.log](check_core.log) and [directed_bounds.log](directed_bounds.log). [audit_round3.py](audit_round3.py) checks references, axiom reports, saved factor accounting, logs and file consistency. It does not rerun the mathematical computations.

The Lean command below is run with the attempt directory as the initial directory.

```powershell
$here = "$PWD"
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
$env:LEAN_PATH = $here
lake env lean -j1 "--root=$here" "$here\Middle.lean"
```


This exited 0. The [seven new reports](Middle.lean.log) all list only `propext`, `Classical.choice` and `Quot.sound`. In particular `coefficient_minor` identifies every complementary minor with the appropriate coefficient of \(\prod_i(Z+x_i)\) times the Vandermonde, and `coefficient_test` uses the coefficient at \(t=\lceil n/2\rceil\) to give an actual permutation with distinct products. This is \(e_m(X)\), also the coefficient of \(Z^m\) in \(\prod_i(1+x_i Z)\). The inversion and group deductions, Sections 14–17, the large integer computations and the original universal statement are not all formalized. The new exact bounds are computer-assisted paper results. See [round3_audit.log](round3_audit.log) for the consistency checks.


## 18. An effective upper cutoff (Round 4)

**Theorem.** In (3), put \(N=p-1,\ d=N-n,\ w=\log_2 N\). Every instance with \(N\ge 2^{56}\) has a matching. Consequently **the original group statement holds for all \(n\ge 2^{56}\)**. A separate sufficient condition is
\[
       N\ge2^{46},\qquad n>2N/5,\qquad
       (d/N)^2\,n\ \ge\ 192\sqrt{wN}.                         \tag{18}
\]
Together with Section 16 this covers, for example, all \(N\ge2^{48}\) with \(d\ge N/100\). The lower bound \(n>2N/5\) in (18) just separates the range already covered by Section 16.

These are paper results. The argument gives an explicit cutoff independently of the asymptotic theorem in Section 11. For context, [Li's v2 abstract](https://aixiv.online/abs/2612.07243) reports a cutoff of \(2^{358}\). The proof below uses neither that cutoff nor the preprint's proofs or programs. I did not establish the general rank conjecture of Section 14. The new argument bypasses it.

The key is to choose a partial matching **with room to complete it**. Section 19 proves a quantitative rounding lemma by giving every remaining vertex the same probability of removal. Section 20 sets aside a matching of specially chosen triples in a dense cyclic group. Section 21 proves that it absorbs the leftover vertices whenever their total sum is zero. In Section 22 there are enough extra colors to set some aside instead. All three parts of a triple system are treated as separate copies of their ground sets, even when values in different parts coincide.

### 18.1. The dense assertion and its application

Here is the version with **prescribed outputs** proved in Sections 19–21.

**Dense theorem.** Let \(G=\mathbb Z/N\mathbb Z\), \(N\ge2^{56}\), and let \(P_1,P_2,P_3\subseteq G\) have equal size \(n\ge .997N\). They can be partitioned across the three parts into triples \(x+y+z=0\) if and only if
\[
                \sum P_1+\sum P_2+\sum P_3=0 .                 \tag{19}
\]
Necessity follows by summing the triples. In the application \(P_1,P_2\) are the images of \(X,[n]\) under a group isomorphism from the multiplicative group of the field. Take \(P_3\) to have the required sum. Such a subset exists whenever \(1\le n<N\). The ordinary integer sums of \(n\) distinct representatives from \(0,\ldots,N-1\) fill an interval of length \(n(N-n)\ge N-1\), measured as the difference of its endpoints. Starting from \(0,1,\ldots,n-1\), add \(a\) to all entries and 1 more to the last \(b\), for any increment \(an+b\le n(N-n)\) with \(0\le b<n\). The negatives of the third coordinates now give distinct outputs.

If \(N\ge2^{56}\) and \(n<.997N\), either \(n\le2N/5\) and Section 16 applies, or (18) holds by Section 22. This proves the claimed prime cutoff once the two arguments are established. Section 9 then gives the arbitrary-group result, since every prime divisor under consideration has \(p>n+1\).

### 18.2. Two elementary probability estimates

Here and below log without a subscript is natural. For later use I give details of the concentration bounds. For martingale differences \(\xi_i\) with \(|\xi_i|\le b\) and a deterministic bound \(V\) on the sum of conditional variances,
\[
      \Pr\left(\left|\sum_i\xi_i\right|\ge t\right)
       \le 2\exp\left(-\frac{t^2}{2(V+bt/3)}\right).
\]
Indeed for \(0<\lambda<3/b\), expand the conditional exponential in a series and use \(j!\ge 2\cdot 3^{j-2}\) for \(j\ge2\). Its conditional expectation is at most
\(\exp(\lambda^2\mathbb E_{i-1}\xi_i^2/(2(1-\lambda b/3)))\).
Subtracting these exponents in the exponential of the running sum gives a nonnegative supermartingale of initial value 1. Use Markov's inequality with \(\lambda=t/(V+bt/3)\) and apply the same proof to the negatives. Zero variance is immediate.

For a sum \(Z=\sum_i Z_i\) of indicators that are functions of independent random inputs, suppose each input is read by at most \(L\) of the indicators. For \(0<\eta\le1\) we will use
\[
 \begin{array}{ll}
 \Pr(Z>(1+\eta)M)\le \exp(-\eta^2 M/(4L))&(\mathbb EZ\le M),\\
 \Pr(Z<(1-\eta)M)\le \exp(-\eta^2 M/(2L))&(\mathbb EZ\ge M).
 \end{array}
\]
Indeed, for nonnegative factors \(g_i\) depending on the same inputs as \(Z_i\),
\(\mathbb E\prod_i g_i\le\prod_i(\mathbb E g_i^L)^{1/L}\).
Integrate out one input at a time. For each input apply Hölder to the at most \(L\) dependent factors, padding by ones. Each such \(g_i\) is replaced by its conditional \(L\)-th power mean over that input. The remaining dependencies can only decrease, and the successive power means combine by iterated expectation. Apply this inequality with \(g_i=\exp(tZ_i/L)\) to obtain
\(\mathbb E\exp(t Z/L)\le\exp((e^t-1)\mathbb E Z/L)\).
Use Markov with \(t=\eta/2\) and \(e^t\le1+t+t^2\) for the upper tail. Use \(t=-\eta\) and \(e^t\le1+t+t^2/2\) for the lower tail.

## 19. A quantitative partial matching lemma

Let \(N\ge2^{46}\), \(w=\log_2 N\). Consider a finite system of triples on at most \(3N\) vertices, with any two vertices together in at most one triple. Give the triples fixed real weights \(0\le a_e\le1\). Suppose all weighted degrees are at most \(D\), where \(N/3\le D\le N\). In this section \(D\) is a degree bound unrelated to the earlier coefficient index. Fix a nonempty set of vertices \(S\) of initial degrees at least \((1-\delta)D\), \(0\le\delta\le1\). Then some collection of pairwise disjoint triples leaves at most
\[
          |S|\left(\delta+\frac{3.5w^{3/2}}{\sqrt D}\right)      \tag{20}
\]
vertices of \(S\) uncovered. In applications \(S\) is just the first part, so this counts the deficit in each part being matched.

**The process.** Put \(h=1/(8N)\), \(q=1-h\), \(Q_i=q^i\), \(b=4.65\sqrt w\), and \(B_i=D Q_i^2+b\sqrt D Q_i\). Stop normally at the first \(T\) with \(Q_T\le2b/\sqrt D\). Thus \(0<T\le .35w/h+1<3wN\), and \(Q_T>2qb/\sqrt D\). At time \(i\) let \(d_v(i)\) be the sum of weights of triples through \(v\) whose **other two** vertices are still present. Track this even for a removed \(v\). Declare failure at the first time through \(T\) when
\[
          |d_v(i)-Q_i^2 d_v(0)|>b\sqrt D Q_i
\]
for some \(v\). Before failure take exactly one of the following actions per step.

* Select a still present triple \(e\) with probability \(h a_e/B_i\) for each such triple. Put this triple in the matching and remove its vertices.
* Remove a single present \(v\) without matching it, with probability \(h(1-d_v(i)/B_i)\) for each such \(v\).
* Make no change with the remaining probability.

Each present vertex has removal probability exactly \(h\). The probabilities are nonnegative and their sum before the no-change option is at most \(3Nh\).

**Tracking degrees.** Conditional on the past, the loss in \(d_v\) lies in \([0,3]\), since the other pairs through \(v\) are disjoint. Its expectation is
\[
   2h d_v(i)-\epsilon_i,\qquad
   \epsilon_i=\frac{h}{B_i}\sum_{e\ni v,\ e\text{ still present}} a_e^2
                      \ \in[0,h].
\]
Indeed the two other vertices can disappear together only by selection of their unique common triple. When \(v\) is gone this correction vanishes. The conditional variance is at most the second moment of the loss, at most \(6h d_v(i)\le9hD Q_i^2\) for \(i<T\).

Fix \(v\) and a horizon \(s\le T\). Write \(r=1-2h\). Center the increments by their conditional expectations and take them to be zero after the process has stopped. Up through a possible **first** failure at \(s\), iteration of the recurrence for \(d_v\) gives \(r^s d_v(0)\), a correction between 0 and \(h/(1-r)=1/2\), and a sum of these martingale differences with weights \(r^{s-1-i}\). The differences after weighting have absolute value at most 3. The variance bound for their sum is at most
\[
   9hD\sum_{i<s}q^{4(s-1-i)}q^{2i}
       \le\frac{9hD Q_s^2}{q^2(1-q^2)} <4.6D Q_s^2 .
\]
The discrepancy \((q^{2s}-r^s)d_v(0)\) is between 0 and \(Dsh^2\). This and \(1/2\) together are less than \(.1\sqrt{wD}Q_s\) using the bounds on \(T,Q_T\). A first failure at this vertex and horizon therefore requires a difference sum of absolute value at least \(4.55\sqrt{wD}Q_s\). The first estimate in Section 18.2 gives probability at most \(2e^{-2w}\), since \(4.55\sqrt{wD}Q_s\le .5D Q_s^2\). The union bound is at most \(18wN^2e^{-2w}<.001\).

**Losses.** Before failure the probability of a single removal for a present \(v\in S\) is at most
\(h(\delta+2b/(\sqrt D Q_i))\). The probability of surviving to time \(i\) with no earlier failure is at most \(Q_i\), by the exact removal probabilities. Thus the probability of being uncovered **and** having a successful run is at most
\[
        Q_T+\delta\sum_{i<T} h Q_i+2bhT/\sqrt D
           \le\delta+3.49w^{3/2}/\sqrt D .
\]
The conditioning cost is small even for positive \(\delta\). The probability \(P\) of failure satisfies \(P\sqrt N\le18w e^{-w/4}<.01\), using \(\log 2<.7\). The displayed upper bound is at most 2, so dividing by \(1-P\) increases it by at most \(2P/(1-P)<.01w^{3/2}/\sqrt D\). Summing over \(S\) and using conditional expectation proves (20).


## 20. Setting aside triples in a dense cyclic group

Assume the hypotheses of Section 18.1, including (19). Use the following three types of zero-sum triples, indexed by \(u\in G\).
\[
 E_1(u)=(u,u,-2u),\qquad
 E_2(u)=(-2u,u,u),\qquad
 E_3(u)=(u,-2u,u).                                             \tag{21}
\]
Keep the type as part of the index even if triples coincide. Use a triple only if all its vertices belong to the given parts. The point of these choices is that for \(l+r+h=0\) we can replace \(E_1(l), E_2(r), E_3(h)\) by
\[
                       (h,l,r),\quad(-2r,-2h,-2l).
\]
Both new triples have sum zero. The three vertices freed, in their respective parts, are exactly \(l,r,h\). The construction requires no halving in the group.

### 20.1. A matching with simultaneous counting properties

Put \(\alpha=1/13\), \(\rho=1/27\). For \(j\le8\) a list of requests has the form \(E_{h_i}(\sigma_i t+c_i)\), where \(h_i\in\{1,2,3\}\), \(\sigma_i\in\{-1,1\}\), \(c_i\in G\), and **the same** variable \(t\) is used throughout. Call it generic if no two entries in the same part from different requests have identical affine functions of \(t\), meaning the same integer slope and the same constant in \(G\). For a matching \(R\) of the indexed triples, count the \(t\) at which the requested triples are all in \(R\) and pairwise disjoint. In particular requesting the same indexed triple twice at a value of \(t\) does not count at that value.

There exists such a matching \(R\) with the following properties.

* \(|R|\le1.001\cdot 3\rho N\).
* Every generic list of length 4 has count at least \(m_4=.94\rho^4 N\). For length 8 the lower bound is \(.605\rho^8 N\).
* A list is called **separated** if its doubled parameters \(2\sigma_i t+2c_i\) are pairwise different as affine functions. For every separated list of length \(j\in\{3,5,6,7,8\}\), the count is at most \(V_j\), where
\[
 V_j=\begin{cases}
            1.02\rho^j N&j=3,5,6,\\
            1.11\rho^7 N&j=7,\\
            1.48\rho^8 N&j=8.
        \end{cases}
\]

**Proof.** Each vertex occurs in at most four indexed triples because doubling in a cyclic group has fibers of size at most two. An eligible triple has at most nine other eligible triples meeting it. Activate each eligible triple independently with probability \(\alpha\). Retain a triple only if active and no neighbor is active. For a triple with \(b\) neighbors the latter rule gives probability \(\alpha(1-\alpha)^b\ge\alpha(1-\alpha)^9>\rho\). Thin it independently, using a private coin with success probability \(\rho/(\alpha(1-\alpha)^b)\), to give marginal \(\rho\). The result is a matching.

A fixed disjoint eligible list of \(j\) triples survives together with probability between \(\rho^j\) and \(\alpha^j\). For the lower bound, shared neighbors have to be inactive only once. The upper bound just requires activation. For a generic list at most \(4j(N-n)\) values of \(t\) are lost to missing vertices, by the slopes in (21). At most \(3\binom j2\cdot4\le336\) further values are lost to equalities. Different slopes give a nonzero coefficient of magnitude at most 4, and equal slopes with unequal constants cause no loss. Thus the mean count is at least
\((1-.012j-336/N)\rho^jN\) for a generic list and at most \(\alpha^j N\) for any list.

For a separated list, consider a \(t\) with all \(j\) triples eligible and disjoint. Their retention events are independent unless some other triple meets two of them. Such a neighbor must meet them in different parts. Write \(u,v\) for the two requested parameters. The two shared coordinates have values \(a u,b v\) with \(a,b\in\{1,-2\}\). A triple of (21) has two equal coordinates and a third equal to minus twice either one. Thus a necessary condition at the two distinct parts is one of
\[
              a u=b v,\qquad a u=-2b v,\qquad -2a u=b v .
\]
Allow all three equations for each choice of the two distinct parts. None is an identity in \(t\). Indeed equality of the absolute slopes requires equal multipliers on the two parameters, either 1 or \(-2\), as is seen by checking \(a,b\in\{1,-2\}\). Equality of the affine functions would then make \(2u\) and \(2v\) identical functions. A nonidentity has at most eight solutions in \(G\) since a nonzero slope difference has magnitude at most eight, and an unequal constant with zero slope gives none. The exceptional count is bounded by \(\binom82\cdot6\cdot3\cdot8=4032\). Thus the mean is at most \(\rho^jN+4032\).

Group the two private coins at each indexed triple into a single independent random variable. Fix one such variable and one request in the list. Among the triples of the request's type, at most four meet the fixed triple, including the fixed triple itself if the types agree. Indeed the three coordinates give equations on the requested parameter with at most \(1,1,2\) solutions in some order. A requested parameter runs bijectively through \(G\). Thus one variable affects at most \(4j\le32\) trials for the list. In the sum counting \(|R|\) the corresponding bound is 10. This gives \(L=32\) in Section 18.2.

For clarity the following are the mean bounds \(M\) and deviations used in that estimate.

| Test | Tail | \(M\) | \(\eta\) |
|---|---|---:|---:|
| Size of \(R\) | upper | \(3\rho N\) | .001 |
| Generic, \(j=4\) | lower | \((1-.012j-336/N)\rho^jN\) | .01 |
| Generic, \(j=8\) | lower | \((1-.012j-336/N)\rho^jN\) | .33 |
| Separated, \(j=3,5,6\) | upper | \(\rho^jN+4032\) | .018 |
| Separated, \(j=7\) | upper | \(\rho^jN+4032\) | .10 |
| Separated, \(j=8\) | upper | \(\rho^jN+4032\) | .45 |

Each adjusted bound \((1\pm\eta)M\) implies the claimed one. Every tail probability is less than \(e^{-6.5w}\). To check this, use the full \(M\) for the lower bounds and just \(\rho^jN\) in the upper-tail exponents for separated lists. Substitute \(w=56\), then use the increase of \(2^w/w\) and the decrease of \(1/N\). The endpoint checks are in Section 24.1. There are fewer than \(100(6N)^8<2^{9w}<e^{6.5w}\) tests, so all the properties hold simultaneously for some \(R\).

### 20.2. Matching most of the remaining vertices

Remove \(R\). Each part has size \(u=n-|R|\ge .885N\). The full set of allowed triples on these remaining vertices is linear, meaning that two vertices occur together at most once. Each vertex has degree between \(2u-N\) and \(u\). Indeed its partner in either other part determines the third vertex uniquely, and at most \(N-u\) of these choices fail.

We first put nonnegative weights at most \(2.5/N\) on the triples, with total weight 1 at every vertex. Write \(\lambda=(N-u)/u\le115/885\), so the degrees belong to \([(1-\lambda)u,u]\). Start with weight \(1/(u(1-\lambda/2))\) on each triple. The initial deficits \(r_v\) from degree 1 have absolute value at most \(\lambda/(2-\lambda)\). At every stage the deficits have the same average \(\bar r\) in each part, since each edge covers one vertex per part. Put \(f_v=r_v-2\bar r/3\) and add \((f_x+f_y+f_z)/u\) to the weight of each triple \((x,y,z)\).

At \(v\) this would add \(r_v\) to the degree if its own contribution occurred \(u\) times and the other two lists each ran through a full part. Indeed the average of the \(f\)'s in each part is \(\bar r/3\). The actual error is at most \(3\lambda\max |f_v|\) by the degree bound and pair uniqueness. Since \(\max |f_v|\le(5/3)\max |r_v|\), the maximum absolute deficit contracts by a factor at most \(5\lambda<1\). Summing the absolute corrections on each edge gives at most
\[
    \frac{5\lambda}{u(2-\lambda)(1-5\lambda)} .
\]
This is a fraction \(c=2.5\lambda/(1-5\lambda)<1\) of the starting weight. The limiting weights are positive and at most \((1+c)/(u(1-\lambda/2))<2.5/N\), and the deficits tend to zero.

Scale the weights by \(N/2.5\) and apply Section 19 with \(D=N/2.5,\delta=0\). All three parts have equal numbers of leftovers. If necessary undo a few triples of this partial matching to make that number \(k\) even and at least 4. This costs at most four triples and there are enough matched triples. Since \(3.5\sqrt{2.5}<5.6\), we get
\[
       4\le k\le5.6w^{3/2}\sqrt N+4 < N/4 .   \tag{22}
\]
For the strict inequality check \(w=56\) and use the decrease of \(w^{3/2}2^{-w/2}\). Only triples outside \(R\) are undone. All triples used so far sum to zero, so the three leftover lists have total sum zero. They are disjoint from \(R\) in each part.

## 21. Absorbing the leftovers

### 21.1. A cyclic system of rearrangements

Index the leftovers \(x_i,y_i,z_i\) cyclically modulo \(k\). We can order them and choose \(s_i\) with
\[
             s_i-s_{i-1}=x_i+y_{i-1}+z_{i-1}
\]
with every value occurring at most \(5(w+1)\) times **in each** of the four lists below.
\[
       s_i,\qquad s_i+y_i,\qquad s_i+z_i,\qquad s_i+y_i+z_i.
\]

Indeed order \(y,z\) arbitrarily, fix \(x_0\), and start with \(s_0=0\). Assign the remaining \(x_i\) in order of \(i=1,\ldots,k-1\), in batches. If \(r\) elements are available at the start of a batch, assign \(\lceil r/2\rceil\) of them in that batch. After \(j<\lceil r/2\rceil\) assignments in it, each of the \(r-j>j\) choices gives a different candidate value in each one of the four lists. Score each choice by adding the numbers of previous occurrences of its four values in their respective lists **within this batch**. The sum of scores is at most \(4j\), so a choice of score at most 3 exists. Use it. In any one list within any batch no value occurs more than four times. There are at most \(w+1\) batches, since at most half the choices remain after each one. Including index 0 gives the stated bound. The unused equation at index 0 holds by the zero total sum.

Translate the whole family \(s\) by a common constant to ensure \(2s_i\ne-2y_i,-2z_i\) for every \(i\). At most \(4k<N\) constants are excluded, since any equation for twice the translation has at most two solutions. This also ensures \(s_i\ne-y_i,-z_i\) and preserves all four multiplicity bounds. After doubling any of the four lists, its maximum multiplicity is at most \(10(w+1)\).

For free choices \(a_i\in G\) put
\[
     c_i=s_i-a_i,\qquad b_i=a_{i-1}-a_i+y_{i-1},\qquad
     d_i=-x_i-b_i .
\]
Use (21) to free the following two triples of vertices for each \(i\).
\[
   (a_i,b_i,-a_{i-1}-y_{i-1}),\qquad
   (c_i,-c_{i-1}-z_{i-1},d_i).                                  \tag{23}
\]
Each sums to zero, the second by the equation for \(s_i\). After the releases put in
\[
            (x_i,b_i,d_i),\qquad(a_i,y_i,-a_i-y_i),\qquad
            (c_i,-c_i-z_i,z_i).
\]
These also sum to zero and consume exactly the freed vertices and the leftovers, by a cyclic reindexing. Thus it suffices to have all \(6k\) requested triples of \(R\) present and distinct. This is the step for which the full counting properties of Section 20.1 were arranged.

### 21.2. Choosing the parameters

Group the requests into
\[
 \begin{aligned}
 A_i(a_i)&=\big(E_1(a_i),E_1(s_i-a_i),E_3(-a_i-y_i),E_2(a_i-s_i-z_i)\big),\\
 B_i(b_i)&=\big(E_2(b_i),E_3(-x_i-b_i)\big).
 \end{aligned}                                                  \tag{24}
\]
The \(A_i\) list is generic. Among pairs of equal slopes, the only possible identities in a common part would require \(s_i=-y_i\) or \(s_i=-z_i\). The \(B_i\) list is always generic. This follows by substituting (21) into (24).

For each odd \(i\), independently choose \(a_i\) uniformly among the at least \(m_4\) good values for \(A_i\). This gives an odd group of four requested triples. For an even \(i\), write \(p'=a_{i-1},q'=a_{i+1}\). The indices \(i-1,i+1\) are distinct since \(k\ge4\), though the values may coincide. With these two neighboring values fixed, form the list in the variable \(t=a_i\)
\[
       A_i(t),\qquad B_i(p'-t+y_{i-1}),\qquad
                         B_{i+1}(t-q'+y_i).                     \tag{25}
\]
If this list is nongeneric declare a local bad event and take the even group to be empty. Otherwise choose uniformly among its good values with three additional exclusions.

1. Avoid every triple meeting one in either neighboring odd group. This excludes at most \(8\cdot8\cdot3\cdot2=384\) values, by the slopes of the coordinates.
2. Require the six requests \(A_{i-1}(p'),B_i(p'-t+y_{i-1})\), considered as functions of \(p'\) with \(t\) fixed, to be separated. Require the same for \(A_{i+1}(q'),B_{i+1}(t-q'+y_i)\) as functions of \(q'\). The four requests of either \(A\) are internally separated by the stronger condition on \(2s\) in Section 21.1. Each \(B\) has opposite slopes. For each cross comparison with equal slopes the equation on \(t\) has coefficient \(2\) or \(-2\). At most \(2\cdot4\cdot2\cdot2=32\) further values of \(t\) are excluded.
3. Require separation of the eight requests in \(A_{i-1}(p'),A_i(t)\) when \(b_i\) is held fixed and \(t=p'+y_{i-1}-b_i\) is substituted, viewing them as functions of \(p'\). Impose the analogous condition on \(A_{i+1}(q'),A_i(t)\) for fixed \(b_{i+1}\), using \(t=q'-y_i+b_{i+1}\). For neighbors already chosen, each equal-slope cross comparison excludes at most two values of \(t\). Indeed the two doubled affine functions agree identically just when they agree at the chosen neighbor value, which tests a constant against \(\pm2t+\text{constant}\). This costs at most \(2\cdot4\cdot4\cdot2=64\) values.

At least \(m_8=.60\rho^8N\) values remain, since \(.005\rho^8 N>384+32+64\). Use a separate independent random seed for each even choice. Every \(B_i\) occurs exactly once.

The probability of nongenericity in (25) is at most \(120/m_4\). Only comparisons across the three displayed lists matter. For equal slopes in \(t\), equality of the constants is an equation in the two neighboring variables. At least one has coefficient of magnitude 1 or 2, because one list involves just \(p'\), one just \(q'\), and one neither. Conditioning on the other variable rules out at most two values for this one. There are at most \(3(4\cdot2+4\cdot2+2\cdot2)=60\) comparisons.

### 21.3. Individual probabilities

Use as a group's seed set the independent random inputs on which it is defined. For an odd group this is its own seed. For an even group it consists of that seed and the two neighboring odd seeds. An \(A\) list is a sublist of one group, and the same holds for a \(B\) list. For a request in such a sublist and any specified value of its parameter, the probability that it is present in the sampled group with that parameter is at most, respectively,
\[
       F_A=\frac{2}{\rho^4N},\qquad
       F_B=\frac{3}{\rho^2N}.                                    \tag{26}
\]
For odd groups \(1/m_4\le F_A\) suffices. For an even group's \(A_i\), prescribing the parameter fixes \(t\). For a successful choice the four requests of the left neighbor and the two in the middle list of (25) have to be disjoint and in \(R\). As functions of \(p'\) these form a list of six requests with slopes \(\pm1\) in their parameters. By the second exclusion these six are separated. Thus at most \(V_6\) values of \(p'\) work. The same holds on the right for \(q'\). Each pair of neighboring choices has probability at most \(1/m_4^2\), and each fixed \(t\) then has conditional probability at most \(1/m_8\). This gives \(V_6^2/(m_4^2m_8)<F_A\).

For a request in the middle list of (25), prescribing its parameter fixes \(b_i\), so \(t=p'+\text{constant}\). The left neighbor's four requests and \(A_i(t)\) form a list of eight in \(p'\). Their disjointness and separation were imposed in the first and third exclusions. There are at most \(V_8\) choices, and then at most \(V_6\) choices on the right by the second exclusion. This gives \(V_8V_6/(m_4^2m_8)<F_B\). Interchanging left and right covers the final list of (25).

### 21.4. How many collisions are possible

For each pair of groups take the event of a common vertex in the same part. An empty group gives no collision. Since \(R\) is a matching of indexed triples, two requests collide only if they ask for the **same type and the same parameter**. The numbers of requests of the three types are \(2,1,1\) for an odd group and \(2,3,3\) for a nonempty even group. Hence the numbers of same-type comparisons are \(c=6,10,22\) for odd–odd, mixed and even–even pairs, respectively.

Call an event local if it is a nongenericity event in (25) or a collision of groups with intersecting seed sets. Neighboring odd and even groups are disjoint by construction. Two even groups, conditional on all odd seeds, use independent choices with each nonempty group sampled from at least \(m_8\) values. In every request the parameter varies bijectively with that group's \(t\). Hence the probability of any local event is at most \(\max(120/m_4,22/m_8)\).

Consider two groups with disjoint seeds. Fix a same-type comparison, one request in each group. Express the parameters in the two **sublists** containing those requests as functions of the common parameter \(r\) in that comparison. These are functions \(\pm r+\text{constant}\). In the combined list retain the compared request once, giving length \(j=7,5,3\) for two \(A\)'s, one of each, or two \(B\)'s. Call a group pair exceptional if any such comparison gives a combined list which is not separated.

**Number of exceptions.** For each fixed group there are at most \(2560(w+1)\) exceptional partners. Each separate sublist is separated, and the compared request itself cannot have a further identical doubled parameter in either sublist. Thus an exception requires an identity between two other requests, one from each side. In an \(A_i\) list the four parameters can be written
\[
             u,\quad v,\quad -u-y_i,\quad -v-z_i,\qquad u+v=s_i .
\]
Expressing one as a function of any other gives, up to sign, the following six possible offsets, one for each unordered pair:
\[
      s_i,\quad y_i,\quad z_i,\quad s_i+y_i,\quad s_i+z_i,\quad
                     s_i+y_i+z_i .
\]
In \(B_i\) the offset is \(-x_i\). For fixed ordered roles in either kind of sublist each doubled offset has multiplicity at most \(10(w+1)\) as the sublist index varies, by Section 21.1 and distinctness within \(x,y,z\). The first group has at most \(4\cdot3+2\cdot2=16\) ordered choices of the compared request and another in its sublist. For the partner there are at most 16 ordered roles as well, allowing the \(A\) list and both possible \(B\) lists. Once the roles are fixed, equality of the doubled offsets is necessary, so at most \(10(w+1)\) partner indices work. A sublist index in any fixed role determines its group. This gives the claimed bound. By independence and (26), even an exceptional collision has probability at most \(22F_A\).

**Ordinary pairs.** For a nonexceptional pair the combined list is separated. If the collision occurs, all its requests must be in \(R\). These are pairwise disjoint unless two different entries specify the same indexed triple at that value of \(r\). Such coincidences cost at most \(2\binom72=42\) values, since identical affine parameters are excluded and the slopes are \(\pm1\). Hence at most \(V_j+42\) values of \(r\) need be considered. For each one, independence bounds the probability by the product of the bounds in (26) for the two sublists. Thus the probability per comparison is at most
\[
       \max\big((V_7+42)F_A^2,\ (V_5+42)F_AF_B,\ (V_3+42)F_B^2\big)
                    < F=\frac{10.1}{\rho N}.
\]
Indeed \(V_j+42\le1.12\rho^j N\) in these three cases, and \(9\cdot1.12<10.1\). The event probability is at most \(cF\).

### 21.5. Avoiding all the bad events

Join events sharing an input seed. Give local events weight \(1/2048\), exceptional nonlocal events weight \(121/(\rho^4N)\), and other nonlocal events weight \(11cF/4\). Each weight is at most \(1/2048\) and at least \(11/4\) times its event probability. In particular \((11/4)\max(120/m_4,22/m_8)<1/2048\) already at \(w=56\).

An odd group's seed set intersects those of itself and the two neighboring even groups. An even group's seed set intersects at most two odd and three even groups including itself. Thus all neighbors of any event must mention one of at most four odd and six even groups. There are at most 100 neighboring local events, since each of these ten groups is involved in at most four local pairs and one nongenericity event, counting a nongenericity event at its even group. We can include the whole even seed set for it. There are at most \(10\cdot2560(w+1)\) exceptional neighbors. For each of the four odd groups the sum of \(c\) over all incident ordinary events is at most \((6+10)k/2\). For each of the six even groups it is at most \((10+22)k/2\). Hence the neighboring weights sum to at most
\[
   \frac{100}{2048}+
    10\cdot2560(w+1)\frac{121}{\rho^4N}
           +\frac{11}4\,128kF
      <\frac{100}{2048}+.002+.85 .
\]
For the last two terms use (22) and check \(w=56\), then use the decrease of \((w+1)2^{-w}\) and \(w^{3/2}2^{-w/2}\). By \(-\log(1-u)\le u/(1-u)\), the product of one minus each neighboring weight exceeds \(e^{-1}>4/11\). Each event probability is therefore at most its weight times this product. The local lemma applies by the conditioning induction in Section 9A.1, now with independence from any collection of nonneighbors since their seeds are disjoint from the event's seeds. There is a choice avoiding all events.

This supplies the required \(6k\) distinct reserved triples. Leave the rest of \(R\) alone and perform (23). Indeed the requested triples form a submatching of \(R\). In each part the release and replacement identities use precisely the vertices of that submatching together with the leftovers, each with multiplicity one. No vertex in a retained triple of \(R\) or in the retained partial matching can be used in these replacements. This proves the dense theorem, including for even \(N\). No subgroup or interval assumptions on the three dense sets were used.

## 22. Completing a partial matching with reserved colors

We prove (18). Work multiplicatively in \(\mathbb F_p^\times\), with rows \(X\), columns \(B=[n]\) and colors \(xb\). Put
\[
       \theta=\frac{d}{4N},\qquad H=\sqrt{wN}.
\]
Thus \(0<\theta<.15,\ n>.4N,\ \theta^2n\ge12H\). The approach uses the freedom to choose the output set. It avoids a chain of switches of depth depending on \(N/d\).

### 22.1. A reserved set and the heavily used colors

There is a set \(J\) of colors such that in every row and column its count is within \(2H\) of \(\theta n\), and for every multiplicative character including the principal one,
\[
       \left|\sum_g(1_J(g)-\theta)\chi(g)\right|\le3H .
\]
Choose each color independently with probability \(\theta\). Each row or column count, and each real or imaginary character component, is a sum of at most \(N\) independent variables of range length at most one. The probability of a deviation beyond \(2H\) is at most \(2e^{-8w}\) for each. Indeed the centered log moment generating function for one variable has second derivative a variance under exponential tilting, hence at most \(1/4\) by the range bound. Integrating twice and optimizing Markov's inequality gives this estimate. Use the union bound \(8Ne^{-8w}<1\) and \(2\sqrt2<3\).

For any row and column subsets \(I,L\), character orthogonality and Cauchy–Schwarz therefore give
\[
 \#\{(x,b)\in I\times L:xb\in J\}
     \ge\theta |I||L|-3H\sqrt{|I||L|}.                        \tag{27}
\]
In detail, expand \(1_J-\theta\) by Fourier inversion. The squared character sums over all characters for each of \(I,L\) total \(N|I|,N|L|\), respectively.

Let \(f(c)\) be the total number of cells of color \(c\). Call a color heavy if \(f(c)>(1-2\theta)n\). The mean is \(n^2/N=(1-4\theta)n\). Each nonprincipal character sum on \(B\) is bounded by \(.36w\sqrt N\). Use the proof in Section 16.1 on the shorter of \([n]\) and its complement \(-[d]\). The length is at least 4 here, since \(d^2\ge192N\sqrt{wN}\) by (18) and \(n>.4N\). It is less than \(p/2\), and
\[
  \sqrt p\,\big(.46(\log(p/2)+1.5)+.27\big)<.36w\sqrt N
\]
for \(w\ge46\), using \(\log(p/2)\le.7w\). Parseval for the convolution of \(1_X\) with \(1_B\) gives
\(\sum_c(f(c)-n^2/N)^2\le .36^2 w^2 N n\).
Thus the number \(M\) of heavy colors satisfies
\[
             M\le\frac{.36^2 w^2N}{4\theta^2 n}
                         \le .0027wH .
\]

### 22.2. Rounding and the final repairs

Form the triples \((x,b,xb)\) outside \(J\) and outside all heavy colors, with unit weights. They form a linear system of triples on at most \(3N\) vertices. Row and column degrees are between \((1-\theta)n-2H-M\) and \(D=(1-\theta)n+2H\). Color degrees are at most \((1-2\theta)n<D\). Here \(N/3\le .85n\le D\le N\), since \(2H\le\theta^2n/6\). Apply (20) to the rows. The number \(k\) of unmatched rows, also the number of unmatched columns, satisfies
\[
       \frac{k}{n}\le\frac{4H+M}{D}+\frac{3.5w^{3/2}}{\sqrt D}
                      <.08\theta .
\]
Indeed, dividing the middle expression by \(\theta\) gives an upper bound
\[
   \frac{4+.0027w}{.85\sqrt{12}}\sqrt{\frac{H}{.4N}}
          +\frac{3.5w^{3/2}}{\sqrt{.85\cdot12 H}} .
\]
It is below .067 at \(w=46\) and decreases thereafter, since each term is a positive combination of \(w^c 2^{-w/4}\) with \(c\le5/4\).

Pair off the unmatched rows and unmatched columns arbitrarily. Fix one such pair \(x_0,b_0\) at a time and write the **current** matched cells as \((x_i,b_i)\). At most \(4k\) colors of \(J\) have been used so far. Call a color fresh if it belongs to \(J\) and is currently unused. Let \(I\) be the indices with \(x_0 b_i\) fresh and \(L\) the indices with \(x_j b_0\) fresh. Both lists have size at least
\(\theta n-2H-k-4k>.5\theta n\).
We seek distinct current indices \(i,h,j\) giving four distinct fresh colors in
\[
                 x_0 b_i,\quad x_i b_h,\quad x_h b_j,\quad x_j b_0.
                                                                    \tag{28}
\]

For all but fewer than \(.48n\) current indices \(h\) there are at least six choices of \(i\in I\), \(i\ne h\), for which the first two colors are distinct and fresh. Indeed, suppose a set \(W\) of at least \(.48n\) indices fails this. Put \(a=|I|,\ v=|W|\). Apply (27) to the rows indexed by \(I\) and the columns indexed by \(W\). There are at least
\[
                      \theta a v - 3H\sqrt{av} -4ka-2a
\]
admissible pairs. Here a used color of \(J\) occurs at most once per row, and for fixed \(i\) at most one \(h\) gives equality with \(x_0 b_i\), besides the exclusion \(h=i\). Dividing the two main error terms by \(\theta av\) gives
\[
 \frac{3H}{\theta\sqrt{av}}
       \le \tfrac14\sqrt{\theta/.24}<.20,\qquad
 \frac{4k}{\theta v}\le .32/.48=2/3 .
\]
The lower bound is greater than \(5v\), since \(\theta v\ge .48\cdot12H/.15\) and \(\theta a\ge6H\). This contradicts the definition of \(W\). Interchanging the roles of rows and columns proves the analogous claim for the last two colors, with \(j\in L\) and \(j\ne h\).

There are at least \(n-k>.96n\) current indices. Take \(h\) good on both sides and one admissible \(i\). At most five choices of \(j\) are forbidden, one for \(j=i\) and at most four for coincidences with the first two colors, by injectivity of each of the two last colors as a function of \(j\). This gives (28). Remove the three matched cells and put in the four displayed cells. All earlier rows and columns remain covered, and the number of used reserved colors increases by at most four. Repeating finishes the matching. Using two middle edges lets us account for **all** the previously used colors even when \(\theta\) is small.

This proves (18). For clarity, each row of the following table is sufficient after combining (18) with Section 16.

| \(N\) at least | \(d/N\) at least |
|---:|---:|
| \(2^{46}\) | \(13/1000\) |
| \(2^{48}\) | \(1/100\) |
| \(2^{55}\) | \(3/1000\) |

Indeed \(z^2(1-z)\) increases for \(0\le z\le .6\), and \(\sqrt{w/N}\) decreases in this range of \(N\). Check the lower endpoints with \(z=d/N\). The third row overlaps the dense theorem when \(N\ge2^{56}\).


## 23. An algebraic extension for the intermediate range

The exception at \((n,D)=(7,6)\) in Section 17.2 can be removed by enlarging the equations. This does not extend the old numerical bound \(n\le16384\), but gives a new rational sufficient condition for **every** larger size. It retains the distinguished position in a three-weight expansion, including a correction from an exponent reaching \(n\).

Use the notation of Sections 14 and 17, in particular the coefficients \(a_j\) of (15). Put \(q=n-D\), \(K=N-D\), so \(a_K\ne0\). We assume \(t+2\le D<n\). For \(q\le g\le D-1\), Section 17.1's generating function gives
\[
       a_{g,g+j}=a_j\qquad(0\le j<N).
\]
Indeed its truncation index is \(n-1-g\) in the same range. The two-subscript coefficients here are power remainders, not coefficients of (15).

### 23.1. One weight two

Take \(q+1\le s\le D-2,\ v=n-s,\ A=v-2\), using \(A\) here for an integer. Use \(s-1\) slots of weight 1, \(v\) of weight 0, and one special slot of weight 2. As in Section 14.1, expand (1) with the output powers replaced throughout by
\[
             0,1,\ldots,n-2,\quad n-1+K-s-1 .
\]
The last exponent is at least \(n\). Read the word of weights in the order of these exponents, and put \(u\) equal to its final letter. The slot receiving this last exponent is the mark. If the unmarked shifted exponents are distinct, their word must be one of the following. Exponents on letters denote repetition.

| Case | Unmarked word | Condition |
|---|---|---|
| Ordinary, marked 2 | \(0^v1^{s-1}\) | \(u=2\) |
| Ordinary, marked 0 or 1 | \(0^{A+u}1^i\,2\,0\,1^{s-1-u-i}\) | \(u<2,\ 0\le i\le s-1-u\) |
| Correction | \(0^{v-1+u}1^{s-1-u}\,2\) | \(u<2\) |

Indeed a 1 immediately before a 0 repeats an exponent. A nonterminal 2 in the unmarked word must be followed by 0, since a 1 would repeat its exponent. Two zeros immediately after the 2 are impossible as well. This gives the list, and direct inspection gives distinct unmarked exponents in each row.

In the ordinary cases the shifted unmarked exponents fill \(0,\ldots,n-1\) with \(g=A+u\) omitted. The final shifted exponent is \(g+K\). The unmarked list has one inversion for \(u<2\) and none for \(u=2\). Moving the remainder column into the hole gives determinant
\[
                 (-1)^{s+{\bf1}_{u>0}}\,a_K\Delta(X).
\]
In the correction case the unmarked list fills \(0,\ldots,n-2\) with \(g'=v-1+u\) omitted, followed by \(n\). Here \(q+1\le g'\le D-1\), so \(a_{g',n}=0\). In the two missing coordinates only the coefficient \(a_{n-1,n}=e_1(X)\) of this penultimate column matters. The last exponent equals \(g'+K-1\), and its remainder contributes \(a_{K-1}\). The sign is \((-1)^{n-1-g'}=(-1)^{s+{\bf1}_{u>0}}\). Thus the determinant is the preceding display with \(a_K\) replaced by \(e_1(X)a_{K-1}\).

### 23.2. Two blocks of integer columns

Remove the common \((-1)^s a_K\Delta(X)\) and divide by the product of \(b^A\) over **all** positive-weight slots. The marked slot has power \(A+K\) before division. Factor its \(b^K=b^{-D}\) out as a tag. The exponent apart from the tag is now \(A\) for a mark of weight 0 and 0 otherwise. On each unmarked positive-weight slot subtract \(A\) from its original output exponent. The word table shows the results are nonnegative.

Give the slots in order extra powers \(I,J,z\), where \(I,J\) are increasing nonnegative lists of sizes \(s-1,v\) and \(z\ge0\) is for the special slot. Use
\[
 \sum I+\sum J+z=D-1+(s-1)A .                                \tag{29}
\]
Indeed the unnormalized powers apart from the tag sum to \(\binom{n-1}{2}+A\), and the normalization subtracts \(sA\). The excess over the minimal lists in (29) is the same as at split \(s,v\) in Section 17.2.

Alternate over orderings of \(B\) as before. Each term has sign \((-1)^{{\bf1}_{u>0}}\) times the sign of moving the mark to the front and sorting the unmarked powers. Drop words with repeated unmarked powers after addition of the extras. Form two integer rows \(P,Q\) in columns \((a,L)\) as in (17), using the ordinary and correction cases respectively. If \(Z\) denotes the vector of marked alternants with tag \(b^{-D}\), failure gives
\[
             PZ+Q\,\frac{e_1(X)a_{K-1}}{a_K}\,Z=0.             \tag{30}
\]
Use the old rows of Section 17.2 at \(K=N-D\) directly on \(B\), with zero in the second block. Thus the enlarged test asks for the target \((\mathbf e_{(D-1,(0,\ldots,n-2))},0)\) in the rational span of the concatenated rows \((P,Q)\). The two blocks can be treated as unrelated unknowns. A successful test would force the alternant with powers \(-1,0,\ldots,n-2\) to vanish, which is impossible. The old test is included without change, and no nonvanishing assumption on the correction factor is needed.

At \((7,6)\) the original span has ranks 9 and 10 before and after appending the target. The enlarged rows have ranks **20 and 20**, with 26 rows and two blocks of 16 columns. Here is a certificate giving **four times** the target. Lists are written as strings of digits. A dash in the last column means an old row, and a digit there uses the new weight-two slot.

| Multiplier | \(s\) | \(I\) | \(J\) | \(z\) |
|---:|---:|---|---|---|
| 2 | 3 | 012 | 0134 | – |
| −1 | 3 | 012 | 0125 | – |
| 1 | 3 | 013 | 0124 | – |
| −1 | 3 | 014 | 0123 | – |
| −1 | 3 | 12 | 0123 | 0 |
| −1 | 3 | 02 | 0123 | 1 |
| −1 | 4 | 0123 | 023 | – |
| 1 | 4 | 0123 | 014 | – |
| 1 | 4 | 0124 | 013 | – |

[cut4.py](cut4.py) checks this equality over the integers and the new span for all 16 eligible pairs with \(6\le n\le12\). [verify_cut4.py](verify_cut4.py) independently builds each of the 26 rows from all \(7!\) slot permutations, without the word table or permanent recurrence, and verifies the nine-row combination in both blocks. It also checks the determinant signs and coefficients in quotient rings with generic reflected gaps, including nonzero correction terms. No assertion of uniform rank follows from the finite tests.


## 24. What remains after Round 4

Any failure of the **original** assertion would give a failure of (3) with
\[
 \boxed{\quad n\ge16385,\qquad n+2049\le N=p-1<\min(5n/2,2^{56}),
                 \qquad p\equiv1\pmod 8 .\quad}
\]
Moreover, if \(N\ge2^{46}\), the strict reverse of the last inequality in (18) must hold. For example \(2^{55}\le N<2^{56}\) would require \(N-n<3N/1000\). These are necessary conditions only. The squaring, subgroup, half-order, switching and coefficient restrictions in Section 17.3 still apply. In addition the enlarged span of Section 23 must miss its target. Conversely any failed prime instance would already disprove the group assertion, by taking the additive group of \(\mathbb F_p\).

The remaining range is finite but far too large for the integer sieve in Section 15. The dense proof needs enough disjoint reserved triples to handle all the leftovers in (22). The proof of (18) instead needs enough spare colors to satisfy the two incidence bounds preceding (28). Neither estimate covers the full intermediate range. I have no example of a failure, no proof of the universal assertion and no reduction to an established fundamental barrier.

A concrete algebraic question is whether in (30) the combinations of the ordinary rows whose correction blocks sum to zero, together with the two-weight rows, always span the target for \(t+2\le D<n\). This question makes sense over the rationals without choosing a prime. In the centered case \(N=2D\), (15) even gives \(a_{K-1}=0\), so the correction block can be dropped entirely. A sufficient result for just that case could also use the full coset in (16).

### 24.1. Reproduction and scope of the checks

In the attempt directory run the following with assertions enabled. The matrix calculations use the same local Python FLINT installation as in Section 17.4, with one thread. The other two numerical scripts use the Python standard library. The logs are saved outputs. The Round 2 and 3 audit entry points check metadata specific to their own round, so use the current audit below on the updated files.

```powershell
python -B -u .\thresholds4.py
python -B -u .\verify_absorb4.py
python -B -u .\cut4.py
python -B -u .\verify_cut4.py
python -B -u .\audit_round4.py
```

* [thresholds4.py](thresholds4.py) checks the numerical endpoints with rational bounds, integer square roots and exponential series. See [thresholds4.log](thresholds4.log). The monotonicity and probability arguments are on paper.
* [verify_absorb4.py](verify_absorb4.py) checks the affine comparisons and 1,944 symbolic cases of the common-neighbor calculation, plus 16,254 concrete pairs with a common neighbor. It also checks the batch ordering on 54 cycles, 15,174 ordinary and 1,470 exceptional comparisons after fixing a common parameter, and the six- and eight-request exclusions in 112 full sweeps of the variable. It checks dependency neighborhoods on even cycles of lengths 4 through 500 and the exact change of vertex multisets in 840 examples, 581 with disjoint vertices. It enumerates the one-step means and second-moment bounds in 54,144 vertex and state pairs in small weighted addition tables. It also checks ten exact weight updates on each of 30 dense tables and 800 four-edge repairs in 80 small examples with an enlarged palette. These examples test the formulas and the repair operation. They do not establish the large-order existence estimates. See [verify_absorb4.log](verify_absorb4.log).
* [cut4.log](cut4.log) and [verify_cut4.log](verify_cut4.log) give the span and certificate replays of Section 23. The additional 4,320 quotient determinant comparisons at sizes 6 through 13 include 3,600 nonzero ordinary values and 540 nonzero corrections. The polynomial coefficients outside the gap are seeded test data.
* [audit_round4.py](audit_round4.py) checks the original statement, the new and earlier axiom reports, logged outcomes, file references and earlier candidate accounting. It does not recompute the old large integer rows or determinants. See [round4_audit.log](round4_audit.log).

For the new Lean source start in the attempt directory and run

```powershell
$here = "$PWD"
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
$env:LEAN_PATH = $here
lake env lean -j2 "--root=$here" "$here\Absorb.lean"
```

This exited 0. The [nine axiom reports](Absorb.lean.log) use only `propext`, `Classical.choice` and `Quot.sound`. The file proves the cyclic doubling bound, the existence of a potential for given orders, a common translation to avoid the listed coincidences, the release identity for (21) and the rearrangement in (23). The theorem `batch_choice` verifies the greedy step of Section 21.1. Given the previously chosen values in four lists of length \(j\) and more than \(j\) available choices, some choice has total score at most 3. The theorem `absorb` proves the exact equality of the three vertex multisets together with the zero-sum conditions. Their use as matchings requires disjoint inputs, which Sections 21.2–21.5 obtain on paper. The full iteration of the batch ordering, the existence of the random choices, the analytic estimates and the full group theorem have no Lean verification here.


## 25. Round 5. A monotone extension and a longer complementary interval

**Result.** In the prime problem (3), write \(N=p-1\) and \(d=N-n\). Each of the following is sufficient, in addition to the earlier cases.
\[
 d\le6144,\qquad 200(d+1)\le9N,\qquad N\ge2^{22}. \tag{31}
\]
The first bound uses an integer computation. The proof of the other two uses the first bound to handle very few missing colors. The main new idea is to improve the distribution of unused colors **after** matching all but one row. A random walk changes the matching, and a stronger version of the spare-position lemma controls what happens when the walk is cut into pieces. We then find short cycles to release the few colors needed for the last row. For a larger proportion of unused colors we instead find cycles by a directed graph argument with two successive sets of available colors.

### 25.1. Complementary intervals

We can suppose \(n\ge16385\) by Section 15.2, \(p\equiv1\bmod8\) by Section 8 and \(d\ge2049\) by Section 15.3. In particular \(p>16384\). Put \(\epsilon=d\bmod 2=n\bmod2\). By (11), (16), and the exclusion of \(r=1\), it suffices to check
\[
 2\le r\le\left\lfloor(d-2\epsilon)/4\right\rfloor
 \quad\text{and also}\quad r=\lfloor d/2\rfloor .
\]
The last alternative includes **odd** \(d\). We need no other information about the coset in (16).

For \(E_j=e_j(1,\ldots,d)\) compute the integer gcd of \(E_r\) and \(E_{d-r}\), using the left side of (12) instead of \(E_{d-r}\) when \(2r=d\). The two tests in the noncentral case are (11) at powers \(1,-1\), since inversion reverses the coefficients up to a unit. Strip all prime factors through 16384 by repeated gcd with the primorial. A remaining integer \(R>1\) must be divisible by any surviving \(p\). Start \(M=8\). For successive odd primes \(u\), form the elementary coefficients \(F_j=e_j(1^u,\ldots,d^u)\bmod R\). If \(\gcd(R,F_r,F_{d-r})=1\), then \(u\mid p-1\) by (11) at \(u,-u\), and we multiply \(M\) by \(u\). Reaching \(M\ge R\) rules out \(p\), since \(M\mid p-1\) and \(p\le R\).

| \(d\) | Short range and even centers | Additional odd centers | \(R>1\) | Unresolved |
|---|---:|---:|---:|---:|
| 2049–4096 | 1,570,816 | 1,024 | 11 | 0 |
| 4097–6144 | 2,619,392 | 1,024 | 11 | 0 |

[gap5.py](gap5.py) performs the first count, including 2,048 even centers, by the recurrence \(E_j(d)=E_j(d-1)+d E_{j-1}(d-1)\). A separate enumeration of (16) detected the missing odd centers in these runs. [checks5.py](checks5.py) fills this gap by a descending in-place recurrence, testing \(\gcd(E_r,E_{r+1})\) when \(d=2r+1\). Every such gcd strips to 1. This gives **4,192,256** pairs in total. The same script checks all 22 nonunit residuals for primality by trial division and independently recomputes the field coefficients by a product tree. Witnesses with a power coprime to \(p-1\) occur 7 times at 3, 13 times at 5 and twice at 7. The original large gcd runs have no second full replay.

### 25.2. Matching notation and preservation

For the earlier route through Sections 26–29 we may assume
\[
 n\ge16385,\quad d\ge6145,\quad N<5n/2,\quad N<2^{56}
\]
by the preceding result and Sections 15, 16 and 18–22. In Section 38 we use the upper bound on \(N\) only in the first row of Section 26.3 and the corresponding row of Section 28.2. If \(q\le.0001\) and \(N\ge2^{56}\), apply Section 18.1 directly. The extension lemma and the path criteria below have no upper size restriction. Use additive notation for the cyclic group \(H=\mathbb F_p^\times\) of order \(N\), for instance by taking discrete logarithms. Thus the image \(B\) of the interval \([n]\) consists of its group coordinates. We still use the multiplicative character estimate on the **original** interval. The row set \(X\) in (3) and \(B\) each have \(n\) distinct elements. The color of a cell is the sum of its coordinates. We seek a matching of size \(n\) whose colors are pairwise distinct, called a rainbow matching.

Put
\[
 m=n-1,\qquad D=N-m=d+1,\qquad q=D/N,\qquad a=m/N=1-q .
\]
Here \(D\) has a new local meaning unrelated to the polynomial gap in (15). In particular \(D\ge D_0=6146\). Match any prescribed \(m\) rows into the \(n\) columns by Section 3. Index the pairs by \(1,\ldots,m\), so the colors \(c_i=x_i+b_i\) are distinct. Write \(x_0,b_0\) for the unmatched row and column, \(C_{ij}=x_i+b_j\), and \(F=H\setminus\{c_i:1\le i\le m\}\). The owner of \(c_i\) is \(i\). The \(D\) colors in \(F\) have no owner.

**Monotone extension lemma.** Any smaller rainbow matching on a subset of the prescribed rows can be extended to one on those \(m\) rows, using columns from \(B\) and retaining **every color** already used. The column assignments may change.

Indeed, to insert row \(x\), choose two unused columns \(s,t\) and put \(z=x+t,\ c=s+z\). Reverse the path ending at \(s\) in the graph \(b_i\to c-(x_i+b_i)\) of Section 3. Every old head on this path other than \(s\) becomes a head again, and heads outside it are unchanged. Hence the only old color that could be lost is \(c-s=z\). The column \(t\) is still free and the color \(z\) is now free. Inserting \(x\) at \(t\) restores \(z\) if needed. At each insertion there are at least two free columns. This proves the assertion by induction. The lemmas `reflect_keep`, `insert_keep` and `extend_keep` in [Grow.lean](Grow.lean) verify this in multiplicative notation.

### 25.3. Planning the final changes

An arc \(i\to j\) uses color \(C_{ij}\). A directed simple cycle of matched indices reassigns each of its rows to the next column. A path from 0 back to 0 with distinct interior matched indices uses the unmatched row at the start and the unmatched column at the end. A path and vertex-disjoint cycles give a full matching if their new colors are distinct and every owner of a new color is among the changed indices. All these tests refer to the **original** matching. In particular, an owner already on the path or a planned cycle needs no further change.

We first plan the path, avoiding colors of a set of bad owners. Here are two useful criteria, writing \(s\) for their number.

* A two-edge path is possible if \(m-2s>N/2\). At most \(2s\) indices \(i\) are lost to forbidden colors. Equality \(C_{0i}=C_{i0}\) requires \(x_i-b_i=x_0-b_0\), forcing \(c_i=2b_i+x_0-b_0\). These distinct colors lie in a set of size \(N/2\).
* A three-edge path is possible if \(s<.48m\). Choose \(i\) with \(C_{0i}\) allowed and \(x_i-b_0\) occurring at most twice among \(x_j-b_j\). At most \(m/3\) indices fail the multiplicity test because the \(x_i\) are distinct. For \(j\), we lose at most \(2s\) to forbidden \(C_{ij},C_{j0}\), one to \(j=i\), two to equalities with \(C_{0i}\) and two to \(C_{ij}=C_{j0}\). There is room since \(.04m>5\).

In Sections 26–28 every good owner can be put on a short rainbow cycle with colors in \(F\), avoiding specified lists. For each still needed owner, forbid the other pending owners, all indices already assigned to the path or cycles, and all their new colors. Then plan its cycle. At the end the preceding criterion applies. Section 29 allows a second round of owners and gives its own list counts.


## 26. Choosing a matching with distributed unused colors

For a near matching of Section 25.2 define
\[
 \lambda=\max_{\chi\ne1}\frac1D\left|\sum_{f\in F}\chi(f)\right|
\]
over characters of \(H\). We prove small upper bounds for some near matching by minimizing an exponential sum. The set of prescribed rows can stay fixed.

### 26.1. Potential

Use all \(M=J(N-1)\) real projections \(\psi=\Re(e^{2\pi i j/J}\chi)\), \(0\le j<J,\ \chi\ne1\), indexed with multiplicity. Each has sum zero on \(H\) and takes values in \([-1,1]\). For \(t>0\) minimize
\[
 Z=\sum_\psi e^{t S_\psi},\qquad S_\psi=\sum_{f\in F}\psi(f)
\]
over the finite nonempty set of near matchings. Write \(R=S_\psi/D\) for one projection and \(\Delta=S'_\psi-S_\psi\) for its change under a random replacement by another such matching. We use a **single** replacement law for all projections. Suppose with constants independent of \(\psi\) we have
\[
 {\bf E}\,e^{t\Delta}\le A e^{-btR}+E_0,\qquad 0<b<D,\quad 0\le E_0<1.
\]
Minimality gives \(Z\le{\bf E}Z'\). By concavity of \(y^{1-b/D}\),
\[
 (1-E_0)Z\le A\sum_\psi(e^{t S_\psi})^{1-b/D}
              \le A M^{b/D}Z^{1-b/D}.
\]
For each character some direction is within \(\pi/J\) of the one giving its absolute sum. Taking logarithms therefore gives
\[
 \lambda\cos(\pi/J)
 \le \frac{\log(A/(1-E_0))}{bt}+\frac{\log(JN)}{tD}. \tag{32}
\]

### 26.2. Replacement by a walk

Complete the matched rows to all of \(H\), and separately the matched columns to all of \(H\), pairing the remaining \(D\) on each side arbitrarily as dummy vertices. No condition on dummy colors is imposed. Choose a uniform start \(v_0\) among all \(N\) vertices and an independent word \(f_1,\ldots,f_k\) of independent uniform elements of \(F\). From \(v_{i-1}\) go to the unique \(v_i\) with \(x_{v_{i-1}}+b_{v_i}=f_i\). Each letter acts by a permutation. Conditional on the entire word, every single vertex of the walk is uniform.

Keep the first occurrence of each real vertex. Retain only edges with both occurrences kept, and only the first of these edges for each color. Delete the old diagonal pairs at **all** kept vertices and install the retained edges. This is a rainbow partial matching, since occurrence positions have at most one incoming and one outgoing edge, the kept vertices are distinct, and the new colors are distinct elements of \(F\). If \(w\) vertices were kept and \(e\) edges retained, the monotone extension lemma supplies \(w-e\) more colors while preserving all colors of the partial matching. Fix any deterministic choice of such an extension. Since \(\psi\ge-1\),
\[
 \Delta\le\sum_{\text{kept vertices }v}(1+\psi(c_v))
             -\sum_{\text{retained steps }i}(1+\psi(f_i)).
\]
Let \(Y\) be this right hand side before deleting repetitions, counting all real occurrences and all steps with both endpoints real. Let \(V,W\) count unordered equal pairs of vertex occurrences and of letters respectively. Discarding a repeated vertex loses at most two edges, and discarding a repeated color costs at most one more edge. Thus
\[
 \Delta\le Y'=\min\{2(k+1),\,Y+4V+2W\},\quad
 -2k\le Y\le Y'\le2(k+1),\quad
 {\bf E}(4V+2W)\le \frac{k(3k+1)}D . \tag{33}
\]
For the last bound condition on everything up to the step before the later vertex. At most one of \(D\) possible letters gives equality to any specified earlier vertex. For a pair of letters the probability is \(1/D\). The counts of pairs are \(\binom{k+1}2,\binom k2\), respectively.

We use the following elementary exponential bound twice. For a random variable in an interval of length \(w\), its log moment generating function at \(t\) is at most \(t\) times its mean plus \(w^2t^2/8\). The second derivative is the variance in the exponentially tilted distribution, bounded by the mean squared distance to the midpoint, hence by \(w^2/4\). Integrate twice starting at zero.

### 26.3. Small \(q\), without interval estimates

Put \(z_v=\psi(c_v)\) on real vertices and \(z_v=3\) on dummies. Then
\[
 Y\le 1+\sum_{i=0}^k z_{v_i}-\sum_{i=1}^k\psi(f_i).
\]
Indeed a dummy supplies \(1+3=4\), covering at most two incident omitted edges, each of weight at most 2. Set \(x=(k+1)t\). Conditional on the word, convexity applied to the average over the \(k+1\) slots and uniformity of each vertex give
\[
 {\bf E}\left[\exp\left(t\sum_{i=0}^k z_{v_i}\right)\,\middle|\, f_1,\ldots,f_k\right]
 \le \frac1N\sum_v e^{xz_v}
 \le U-qxR\le U e^{-qxR/U},\qquad
 U=\cosh x+q(e^{3x}-1).
\]
For the middle inequality use the chord bound for \(e^{xy}\) on \([-1,1]\) and \(\sum_H\psi=0\), then subtract the missing \(F\) terms using \(e^{x\psi(f)}\ge1+x\psi(f)\). For the letters, independence gives
\[
 {\bf E}\exp\left(-t\sum_{i=1}^k\psi(f_i)\right)
 \le \exp(-ktR+kt^2/2).
\]
By (33) the cost of replacing \(e^{tY}\) by \(e^{tY'}\) in expectation is at most \(t e^{2x} k(3k+1)/D\), by the derivative bound on this interval. Thus in (32) take
\[
 A=U e^{t+kt^2/2},\qquad b=k+q(k+1)/U,\qquad E_0=t e^{2x} k(3k+1)/D .
\]
Use \(J=32\), \(b\ge k\) and \(\cos(\pi/32)>.995\). Here and below terminating decimals in inequalities are exact.

| Range of \(q\) | \(w\) | \(k\) | \(t\) | Strict upper bound for \(\lambda\) |
|---|---:|---:|---:|---:|
| \(0<q\le.0001\) | 56 | 7 | .037 | .525 |
| \(.0001\le q\le.025\) | 26 | 9 | .021 | .527 |
| \(.025\le q\le.045\) | 18 | 9 | .018 | .570 |

To check the table use \(q\) at the upper endpoint in \(U\), \(D_0\) in \(E_0\), and \(\log(32N)/D\le (w+5)\log(2)/D_0\). In the first row \(N<2^{56}\) by the earlier result. In the other rows with lower endpoint \(l\), use \(N\le D/l,\ D_0/l\le 2^w\) and the decrease of \(\log(32D/l)/D\). The checks in [bounds5.py](bounds5.py) include \(E_0<1\) and use exponential series with a rational tail bound.

## 27. Interval estimates for larger \(q\)

Suppose \(N\ge N_0=2^{22}\). Put \(\eta=.00391\). Every nonprincipal character sum on the matched columns \(B'=B\setminus\{b_0\}\) has modulus at most \(\eta N\). Apply Section 16.1 to the shorter of \([n]\) and its complement \(-[d]\) before taking group coordinates. The full sum is zero and removing one point costs at most 1. In that section's estimate the length here is at least 6145 and at most \(N/2<p/2\), so its harmonic-sum proof applies. The resulting bound divided by \(N\) is at most
\[
 \frac{\sqrt{N+1}\,[.46(\log N+1.5)+.27]+1}{N}<\eta .
\]
It decreases from \(N_0\), as seen by differentiation.

For any color set \(P\), let \(r_x(P)\) count the \(b\in B'\) with \(x+b\in P\). Let \(e_f\) count cells of color \(f\) on the \(m\) matched rows and \(m\) matched columns. Parseval gives
\[
 \begin{split}
 \sum_{x\in H}(r_x(P)-m|P|/N)^2&\le\eta^2 N^2 |P|(1-|P|/N),\\
 \sum_{f\in H}(e_f-a^2 N)^2&\le\eta^2 N^2\,a qN .
 \end{split} \tag{34}
\]
Indeed these are convolutions with \(B'\) or its negative. In the nonprincipal terms bound its transform by \(\eta N\), then use the squared norm of the centered indicator of \(P\) or of the matched rows.

For \(.045\le q\le.37\) use the walk of Section 26 again. At each vertex its expected real contribution to \(Y\) is \(a-qR\), since the real diagonal colors are exactly \(H\setminus F\). Conditional on a letter \(f\), the probability of a real-real step is \(e_f/N\). By the second inequality of (34) the mean of \(|e_f-a^2N|\) over \(F\) is at most \(\eta N\sqrt a\). Therefore the expected subtracted contribution per step is at least \(a^2(1+R)-2\eta\). Combining with (33) gives
\[
 {\bf E}Y'\le kB_* - bR,\qquad
 B_*=aq+a/k+2\eta+(3k+1)/D,\qquad b=k(1-aq)+q .
\]
The range length of \(Y'\) is at most \(4k+2\). Hence (32) holds with \(E_0=0\) and \(\log A=tkB_*+(2k+1)^2t^2/2\). Taking \(J=64,\ k=25,\ t=\sqrt{2k\log(64N)/D}/(2k+1)\) and enlarging the entropy term by the factor \(1/(1-aq)\) gives
\[
 \lambda\le
 \frac{B_*+(2k+1)\sqrt{2\log(64N)/(kD)}}{.998(1-aq)}
 < .4155 . \tag{35}
\]
For the last inequality [bounds5.py](bounds5.py) uses 325 subintervals of width .001. On \([l,u]\) use \(u(1-u)\) for the upper bound on \(aq\), \(1-l\) for \(a\), \(D\ge lN\), and the decrease of \(\log(64N)/N\) from \(N_0\). The minimization only needs the bound for the applicable row of Section 26.3 or (35) separately.


## 28. From the character bound to short rainbow cycles

Use the near matching selected above. On the \(m\) indices put an arc \(i\to j\) if \(C_{ij}\in F\). There are no loops. A given color gives a partial injection in either direction. For nonempty \(S\) of size \(xm\), the number of arcs from \(S\) to its complement, **divided by \(D|S|\)**, in either orientation is at least
\[
 H_*(a,\lambda,x)=a(1-x)
 -\lambda\sqrt{(1-ax)(1-x)(1-a+ax)/x}. \tag{36}
\]
In fact for row and column subsets of sizes \(u,v\) the main term is \(Duv/N\) and the error is at most \(\lambda D\sqrt{u(1-u/N)v(1-v/N)}\), by character orthogonality and Cauchy–Schwarz as in (14). Take \(u=xm,v=(1-x)m\) or interchange them. In the forward orientation, when (34) is available, another lower bound is
\[
 a(1-x)-\lambda(1-ax)-\eta/\sqrt{qx}. \tag{37}
\]
Sum the first estimate of (34) for \(P=F\) over rows in \(S\) using Cauchy–Schwarz to bound the total deviation. Subtract the upper estimate for arcs internal to \(S\), using \(u=v=xm\). Both (36) and (37) improve with increasing \(a\) when the other displayed parameters are held fixed.

### 28.1. Deletion and growth

Fix one orientation. Suppose the normalized cut bound is at least \(h\) for \(r\le x\le 2r\). Repeatedly delete any nonempty set of size less than \(rm\) with fewer than \(hD\) times its size arcs to the rest of the current graph. In total fewer than \(rm\) vertices are removed. Otherwise the union when this threshold is first reached has size in \([rm,2rm)\) and its cut to the remaining vertices violates the full cut bound, by summing the strict deletion inequalities. In the surviving induced graph every nonempty set below threshold has the required cut. Perform this deletion **separately** in the two orientations. Good owners are those surviving both deletions. A search in one direction only needs that direction's surviving graph.

From a good \(u\), start with \(S=\{u\}\) and keep a rainbow path to each reached endpoint in the chosen orientation. Until \(|S|\ge rm\) work in its surviving graph. From that threshold onward use the full graph and the corresponding bounds on its cuts. At each step choose a single new color and add all new endpoints possible in that color, retaining the previously reached endpoints as well. Paths can skip steps. A new endpoint is outside \(S\), hence the extended path is simple.

If at most \(fD\) colors and \(vD\) vertices are forbidden, a normalized cut of at least \(h\) permits growth by a factor of at least
\[
                  1+\frac{h-f-v}{1-f},\qquad h>f+v. \tag{38}
\]
Indeed if \(f'D\) colors are actually forbidden, each costs at most \(|S|\) arcs. Each forbidden endpoint costs at most \(|S|\) further arcs. Average over the \((1-f')D\) remaining colors. The resulting lower bound decreases with \(f'\le f\). Arcs in the chosen color have distinct endpoints. The strict rational form of this averaging step is `grow_one` in [Grow.lean](Grow.lean).

Use disjoint sets of selected colors in the two searches from \(u\), avoiding the lists in Section 25.3. Once both reached sets have size greater than \(.501m\), they share a vertex other than \(u\), since \(.002m>1\). Follow the forward path to it and the reverse of the backward path back to \(u\). The colors are distinct and \(u\) occurs only at the ends. Removing closed subwalks at repeated internal vertices gives a simple rainbow cycle through \(u\). Only the actual cycle vertices and colors need be reserved when planning for a different owner.

### 28.2. Two owners for \(q\le.045\)

The rows are those of Section 26.3 in the same order. In each orientation use the same \(r\) and cut bounds \(h_1,\ldots,h_4\). Their intervals in the full graph are \([r,2r],[2r,.3],[.3,.4],[.4,.501]\), respectively. Deletion supplies the first bound also below \(r\) in the surviving graph.

| Lower \(a\) | Upper \(\lambda\) | \(r\) | \(h_1,h_2,h_3,h_4\) | \(L_0\) | Steps by stage at unit scale |
|---:|---:|---:|---|---:|---|
| .9999 | .525 | .040 | .431, .320, .277, .235 | 190 | 159, 10, 3, 5 |
| .975 | .527 | .090 | .337, .290, .250, .210 | 100 | 80, 3, 2, 3 |
| .955 | .570 | .108 | .241, .220, .200, .170 | 100 | 89, 3, 3, 4 |

There are fewer than \(2rm\) bad owners, and \((1-4r)a>1/2\) in every row. Thus the two-edge path of Section 25.3 exists. Put \(T=1\) in the first row and \(T=D/D_0\) in the other rows. Allow \(L=\lfloor L_0T\rfloor\) steps per direction per owner. At most one previous cycle of length at most \(2L\) has been planned. Counting the path, pending owners, that cycle and the at most \(2L\) colors explored for this owner, we can use the generous upper bounds \(2L+7\) on forbidden vertices and \(4L+6\) on forbidden colors. Thus (38) applies with
\[
 f=(4L_0+6)/D_0,\qquad v=(2L_0+7)/D_0 .
\]

For the first stage the indicated number \(s_1\) of steps at unit scale has growth factor to the power \(s_1\) greater than \(2^w\), with \(w\) from Section 26.3. Therefore \(\lceil s_1T\rceil\) steps suffice to pass \(2rm\) if needed. Indeed \(N\le2^{wT}\), since in the last two rows \(N\le 2^w T\) and \(T\ge1\). For each subsequent interval the listed power of the growth factor exceeds the ratio of its endpoints. Stop a stage on passing its upper endpoint and skip stages already passed. The sum of the four listed step counts plus 1 is at most \(L_0\), so the rounded budget suffices. The two cycles, or fewer if fewer owners need them, complete the matching. This proves the second bound in (31).

### 28.3. Three owners for \(.045\le q\le.37,\ N\ge2^{22}\)

Use (35) and the following parameters.

| \(q\) | Forward \(r\) | Backward \(r\) | \(h\) | \(L\) per direction |
|---|---:|---:|---:|---:|
| .045–.30 | .24 | .24 | .067 | 320 |
| .30–.35 | .17 | .31 | .027 | 520 |
| .35–.37 | .17 | .31 | .0164 | 1120 |

For the first row (36) holds with the stated lower bound on \([.24,.501]\). In the other two rows (36) suffices on \([.31,.62]\), including the entire backward deletion interval. In the forward direction use (37) on \([.17,.34]\), bounding its first two terms together at \(x=.34\) and its error at \(x=.17\), then (36) beyond .34. These estimates cover both the deletion and the growth intervals. In all rows fewer than \(.48m\) owners are bad, so use the three-edge path in Section 25.3.

For one owner, first choose \(P=\lceil N/6000\rceil\) one-edge paths in each direction from \(u\) in the corresponding surviving graph, reserving all \(2P\) colors as distinct. These give distinct new endpoints within each direction. Then grow as above, counting the initial paths as one step per direction. At most two prior cycles of length at most \(2L\) are present. Besides the \(2P\) colors, the total cost of all vertex and color exclusions is bounded by \(10L+15\). Indeed earlier cycles cost at most \(4L\) vertices and \(4L\) colors, further exploration costs at most \(2L\) colors, and the initial path and pending owners fit in the remaining allowance. These bounds also ensure that the two initial batches can be selected successively, since \(hD>10L+15+2P\).

With \(l\) the lower endpoint for \(q\), a lower bound on the fractional gain in (38), even dropping its denominator, is
\[
 g=h-\frac{(10L+17)/N_0+2/6000}{l}>0,\qquad
 (1+g)^{L-1}>.501(1-l)\,6000 .
\]
This proves the required growth from at least \(N/6000\) endpoints. It gives all cycles needed in this range.

All cut intervals in this section are checked in [bounds5.py](bounds5.py). On each subinterval \([x,y]\) of length .001 or .0001, use \(a(1-y)\) for the main term of (36) and \((1-ax)(1-x)(1-a+ay)/x\) for the upper bound on its radicand, at the lower endpoint for \(a\). Compare positive quantities by squaring. The powers in the growth checks are rational.


## 29. Directed cycles for the remaining densities

Suppose \(N\ge2^{22}\), \(.399\le a\le.63\). This covers all remaining densities since \(N<5n/2\) implies \(a>.4-1/N\). Start with any near matching from Section 25.2. We use (34) directly and do not require a bound for \(\lambda\).

### 29.1. Two levels

Initially every vertex is bad at level 0. At level \(j=1,2\) prohibit precisely the diagonal colors of the preceding level's bad vertices. Draw all nonloop arcs in the remaining colors. Call \(u\) good at level \(j\) if, for **any** list of at most \(C_j\) other forbidden vertices and at most \(C_j\) extra forbidden colors, it lies on a simple rainbow directed cycle of length 3 through \(L_j\) in this graph avoiding those lists. All other vertices are bad at this level. Use
\[
 C_2=3(1+L_2),\qquad C_1=3(1+L_2+L_2L_1).
\]
We prove that fewer than \(z_jm\) vertices are bad at each positive level. Let \(z_0=1\). The endpoints of the density interval are denoted by \(l,A\).

| \(l,A\) | \(z_1,z_2\) | \(\gamma\) | \(L_1,L_2\) | \(c_1,c_2\) | \(e_1,e_2\) |
|---|---|---:|---|---|---|
| .399, .55 | .767, .600 | .016 | 23, 23 | .153, .144 | .054, .054 |
| .55, .60 | .799, .610 | .012 | 25, 33 | .144, .111 | .039, .040 |
| .60, .62 | .804, .610 | .009 | 30, 42 | .126, .093 | .036, .037 |
| .62, .63 | .820, .607 | .009 | 34, 63 | .123, .069 | .03482, .03552 |

In this table \(c_j,e_j\) are numerical parameters local to the level, unrelated to diagonal colors or cell counts. Put \(V_*=\eta^2/(4l^3)\). By (34) the sum of squared deviations of the row counts of **any** prohibited color set from their mean over \(H\) is at most \(V_*m^3\).

### 29.2. Finding an expanding subset

Proceed by induction on \(j\). Write \(z=z_j,\ c=c_j,\ e=e_j,\ C=C_j,\ L=L_j\), and let
\[
 b=(1-c)z-Az_{j-1}-e .
\]
The table satisfies \(b>0,\ e^3>3(1-c)V_*,\ e/(1-c)<z\). The mean row count of the prohibited colors is at most \(a z_{j-1}m\le A z_{j-1}m\). If there are at least \(zm\) bad vertices, take a set \(S\) of exactly \(\lceil zm\rceil\) such vertices. For nonempty \(T\subseteq S\) write \(\delta(T)\) for minimum internal outdegree. We claim
\[
       \max_{\varnothing\ne T\subseteq S}
          \big(\delta(T)-c|T|\big)\ge bm-1 . \tag{39}
\]

If this fails, repeatedly remove a vertex of minimum current outdegree. After \(i\) earlier removals the current size \(s\) is at least \(zm-i\). If the removed vertex has prohibited row count \(r\), then \(s-1-r\le\delta(T)<cs+bm-1\). Its row deviation exceeds \(em-(1-c)i\). Sum squares wherever this is positive. The decreasing left-endpoint sum is at least
\[
 \int_0^{em/(1-c)}(em-(1-c)y)^2\,dy
        =e^3m^3/(3(1-c))> V_*m^3 .
\]
These removals exist because \(e/(1-c)<z\). This contradicts (34).

Choose \(T\) attaining the maximum, put \(M=|T|\) and \(\delta=\delta(T)\). As \(M\ge\delta\), we have \(\delta\ge(bm-1)/(1-c)\). For every nonempty \(R\subseteq T\), some \(y\in R\) has at least \(c(M-|R|)\) arcs into \(T\setminus R\). Indeed, take a vertex of minimum outdegree within \(R\) and apply maximality to \(R\), giving \(\delta(R)\le\delta-c(M-|R|)\).

### 29.3. Forcing a rainbow return

Choose \(u\in T\) of indegree at least \(\delta\) by averaging. Fix any two forbidden lists as in Section 29.1. Among in-neighbors of \(u\) retain a set \(I\) of
\[
 h=\left\lfloor\frac{bm-1}{1-c}\right\rfloor-2C
\]
vertices avoiding both the vertex list and forbidden final colors \(C_{wu}\). This is possible by distinctness in a column. For \(y\ne u\) count the \(w\in I\) with \(C_{yw}=C_{wu}\). The sum of these counts is at most \(h\), since for each \(w\) its column has distinct colors. Call vertices with count greater than \(\sqrt h\) heavy. Fewer than or equal to \(\sqrt h\) vertices are heavy. There is an allowed first arc \(u\to v\) avoiding heavy vertices, since \(\delta-2C\ge h>\sqrt h+1\). It is harmless if \(v\in I\).

Suppose there is no allowed simple rainbow cycle through \(u\) of length 3 through \(L\). For \(i\ge1\) let \(R_i\) consist of the endpoints of simple rainbow paths in \(T\) starting with this fixed arc, of length at most \(i\), avoiding the lists and all heavy vertices after \(u\), and avoiding \(I\) after the first step. Then \(R_1=\{v\}\) and \(R_i\) meets \(I\) in at most one vertex.

For \(1\le i\le L-2\), choose \(y\in R_i\) with at least \(c(M-|R_i|)\) arcs to the outside of \(R_i\) in \(T\), and fix a witnessing path to \(y\). Discard destinations in the forbidden list or heavy set, arcs of forbidden colors, and repetitions of vertices or colors of the path, including a return to \(u\). These cost at most \(2C+\sqrt h+(i+1)+i\) arcs. For any remaining arc \(y\to w\) with \(w\in I\), we could close a cycle by \(w\to u\) unless its last color equals an earlier path color (at most \(i\) destinations by column injectivity) or equals \(C_{yw}\) (at most \(\sqrt h\) by the choice of \(y\)). The cycle would have length at least 3 because the first arc is fixed and \(w\) is new. Thus under the supposition, all remaining destinations except these losses lie in \(R_{i+1}\setminus R_i\). It follows that
\[
 M-|R_{i+1}|\le(1-c)(M-|R_i|)+2C+2\sqrt h+3i+8 .
\]
Iteration yields
\[
 M-|R_{L-1}|\le(1-c)^{L-2}M+
          \frac{2C+2\sqrt h+3L+8}{c}<h-1 . \tag{40}
\]
This contradicts \(|I\setminus R_{L-1}|\ge h-1\). The lists were arbitrary, so \(u\) is good, contradicting \(u\in S\). This proves the induction.

For the strict estimate in (40), put \(H_0=b/(1-c)\). Use \(H_0m-2C-3\le h\le H_0m\), since \(c<1/2\), and \(M\le zm+1\). After division by \(m\) the lower estimate on the right increases with \(m\) and the upper estimate on the left decreases. The check at \(m=lN_0\) in [bounds5.py](bounds5.py) also covers \(h>\sqrt h+1\). The two smallest lower margins after multiplication by \(c\) are greater than 100 and 126 in the last row.

### 29.4. Completing the matching

For the path from 0 back to 0 prohibit the diagonal colors of the level-2 bad vertices. Fewer than \(z_2m\) colors are prohibited. We need a slightly stronger path argument than in Section 25.3. There are at least \((1-z_2)m\) choices with \(C_{0i}\) allowed. By \(V_*<.34\gamma^2\), at most \(.34m\) rows have more than \((a z_2+\gamma)m\) prohibited entries in the matched columns. At most \(m/21\) choices have \(x_i-b_0\) of multiplicity greater than 20 among the differences \(x_j-b_j\). Since \(1-z_2-.34-1/21>0\), choose \(i\) passing both tests. The number of \(j\) surviving the two color prohibitions on \(C_{ij},C_{j0}\) exceeds
\[
           (1-z_2(1+A)-\gamma)m>26 .
\]
At most 23 indices remain to be discarded, one for \(i=j\), two for equality with the first color and 20 for equality between the last two colors.

Each of the at most three needed owners of path colors is level-2 good. Plan disjoint level-2 cycles for them as in Section 25.3. For the \(k\)-th such cycle at most \(2+(3-k)+(k-1)L_2\) other vertices and \(3+(k-1)L_2\) colors are excluded, within \(C_2\). The new colors on these cycles are either unowned or have level-1 good owners. List all such owners still outside the planned changes, at most \(3L_2\) in number. Plan level-1 cycles for them. For the \(k\)-th of these cycles the vertex exclusions number at most
\[
       2+3L_2+(3L_2-k)+(k-1)L_1
\]
and the color exclusions at most \(3+3L_2+(k-1)L_1\), both at most \(C_1\). Level-1 cycles use only \(F\). Thus all needed owners are changed and all new colors are distinct. This proves the last range of (31).


## 30. Testing many sizes at once by series inversion

The new upper bound makes the outstanding problem a much smaller finite computation. Fix a prime \(p\) and compute **all** the first middle tests (7) in a range of sizes by a single series inversion. Here we use \(s=\lfloor n/2\rfloor\), independent of the matching notation in Sections 25–29.

### 30.1. The two diagonals

Work first in characteristic zero. Write
\[
 H(t)=\frac{-\log(1-t)}t,\qquad W=zH(W),\qquad U=W/z,\quad U(0)=1 .
\]
Thus \(zU^2=-\log(1-zU)\). For the ordinary field representatives \(1,\ldots,n\), the two identities are
\[
 \begin{aligned}
 e_s([2s])&=\frac{(2s+1)!}{s!}\,[z^s]U,\\
 e_s([2s+1])&=\frac{(2s+2)!}{2(s+1)!}\,[z^s]U^2 .
 \end{aligned} \tag{41}
\]
Indeed the coefficient of \(y^{n+1-s}\) in \(y(y+1)\cdots(y+n)\) is \(e_s([n])\). Expand \((1-t)^{-y}\) by the binomial series and also as \(\exp(-y\log(1-t))\). Comparison gives
\[
 e_s([n])=\frac{(n+1)!}{(n+1-s)!}\,[t^s]H(t)^{n+1-s}.
\]
For \(b=1,2\), Lagrange inversion gives
\[
 [z^{s+b}] W^b=\frac b{s+b}[t^s]H(t)^{s+b}.
\]
For completeness, multiply the left side by \(s+b\) and extract the residue of \(b W^{b-1}W'z^{-(s+b)}\,dz\). Change variable to \(t=W,\ z=t/H(t)\). This substitution preserves residues since a power other than \(-1\) has a formal primitive and \(W'/W\) has residue 1. This proves (41). All denominators used for the queried degrees are units modulo \(p>n+1\), and both prefactors in (41) are nonzero there.

To compute \(U\) to precision \(r\) over the field, start with 1 modulo \(z\) and double the precision, truncating the last step. At an approximation \(u\) set
\[
 v=1-zu,\qquad G(u)=u^2+\log(v)/z,\qquad
 u_{\rm new}=u-\frac{vG(u)}{2uv-1} .
\]
Here \(G'(u)=2u-1/v\) has constant term 1. Taylor expansion in the correction shows that a zero modulo \(z^h\) becomes a zero modulo \(z^{2h}\) within the requested precision. Compute \(-\log v\) by integrating \(-v'/v\) with constant term zero. The largest required integration index is \(r\), less than \(p\). In [diagonal5.py](diagonal5.py) the low part of \(G\) is checked at each step and only the needed upper part of the correction is computed. Any size where the tested coefficient of \(U\) or \(U^2\) is zero is sent to direct field tests (7) with both middle indices and powers prime to \(p-1\). A nonzero test rules out failure because powering by a unit is an automorphism of the multiplicative group.

### 30.2. Finite test and cross-check

For a size interval \([n_0,n_1]\) beyond Section 15.2, it suffices to enumerate primes \(p\equiv1\bmod8\) up to \(\lfloor5n_1/2\rfloor+1\). By Sections 16 and 25–29 the inclusive size interval for each prime is
\[
 \max(n_0,\lfloor 2N/5\rfloor+1)
 \ \le n\le\
 \min\big(n_1,N-6145,\lfloor(191N+199)/200\rfloor\big). \tag{42}
\]
The last term uses the strict inequality \(200(N-n+1)>9N\). Empty intervals are skipped. The base tests are exact polynomial computations in prime fields. Each row of [diagonal5.txt](diagonal5.txt) records \(n,p,u,j,v\), meaning that the first test at power 1 vanished but the coefficient \(e_j(1^u,\ldots,n^u)\) equals \(v\ne0\bmod p\) for an allowed power \(u\) and a middle index \(j\).

[replay5.py](replay5.py) checks the interval counts using trial division for primality and checking both endpoints and their neighbors directly against the inequalities. It independently recomputes each recorded nonzero witness with monic factors in a differently ordered product tree. Every 32nd nonempty prime interval starting with the first in each batch, it regenerates the entire series row and checks it by multiplication and differentiation, without using logarithms in the check.
\[
 U(0)=1,\qquad (zU^2)'(1-zU)=(zU)' .
\]
This equation uniquely determines the row since the coefficient of \(U_i\) after collecting terms in degree \(i>0\) is \(i+1\ne0\bmod p\). The check also compares the entire set of zero positions in these rows to the saved exceptions. This is a sampled replay of full rows, in addition to replaying **all** recorded witnesses. It does not independently recalculate every unrecorded nonzero test.

The run for \(16385\le n\le65536\) checked **59,911,908 pairs** across 3,104 nonempty prime intervals. The first coefficient was zero 867 times. The following table gives the successful second tests. At power 1 it is the other middle index.

| Power \(u\) | 1 | 3 | 5 | 7 | 11 | 13 | Unresolved |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pairs | 437 | 214 | 154 | 45 | 16 | 1 | 0 |

The [main log](diagonal5.log) also reports 2,321 direct comparisons with the elementary recurrence in seven small fields. The [first](replay5.log), [second](replay5b.log) and [third](replay5c.log) replay batches cover all 867 witnesses and 99 entire series rows. Thus (7) and the preceding exclusions give the group assertion through 65,536 by Section 9.

## 31. Remaining problem and verification limits

A failure of the **original group statement** would give a failed prime instance (3) with
\[
 \boxed{\begin{gathered}
   65537\le n\le4005477,\qquad n+6145\le N=p-1<\min(5n/2,2^{22}),\\
   200(N-n+1)>9N,\qquad p\equiv1\pmod8 .
 \end{gathered}}
\]
Indeed take a failed prime instance using Section 9, then apply Sections 8, 15, 16 and 25–30. Conversely a failed prime instance itself violates the original assertion in the additive group of \(\mathbb F_p\). For the original single generator class **every** prime divisor of its order would have to give a failed instance. All the further necessary subgroup, coefficient, support and rank conditions of Sections 17.3 and 23 remain in force. In particular, \(D\) in those earlier algebraic tests has its earlier meaning.

[range5.py](range5.py) counts **72,141 primes and 82,734,426,425 pairs** satisfying just the boxed arithmetic restrictions, before the additional tests. The upper interval endpoint in (42) increases with \(N\) when the artificial size cap \(n_1\) is removed. The largest prime allowed by the size and congruence restrictions is 4,194,217, giving \(n\le4,005,477\). The script also checks each larger integer \(1\bmod 8\) up to \(2^{22}\) for a divisor by trial division. Even without this last short computation, \(N\le2^{22}-8\) gives \(n\le4,005,553\). Thus the stated upper tail for the full group problem follows.

A concrete remaining route is to compute (41) on the prime intervals (42), testing only zeros by further powers, (11) or (12). [range5.log](range5.log) counts 71,213,583,956 required series coefficients of \(U\) before truncation optimizations. About three quarters are in the band \(2^{21}\le N<2^{22}\). Lowering the thresholds for (35) and (40) reduces this computation. The first loses precision by using the entire range of \(Y'\) in the exponential estimate. The second budgets a separate level-1 repair for every edge of every level-2 cycle. The new finite tests establish no nonvanishing theorem beyond the stated range. I do not know a reduction to a fundamental barrier.

### 31.1. Reproduction

Run in the attempt directory using the local one-thread packages from Section 12, with Python assertions enabled. The logs linked below are saved outputs. The first two runs together with `checks5.py` are required for the gap calculation, since the separate odd-center test is in that last script.

```powershell
python -B -u .\gap5.py 2049 4096
python -B -u .\gap5.py 4097 6144
python -B -u .\checks5.py
python -B -u .\bounds5.py
python -B -u .\diagonal5.py 16385 65536 .\diagonal5.txt
python -B -u .\replay5.py 2 65537
python -B -u .\replay5.py 65538 110000
python -B -u .\replay5.py 110001 163841
python -B -u .\range5.py
python -B -u .\audit_round5.py
```

* [gap5.log](gap5.log), [gap5b.log](gap5b.log) and [checks5.log](checks5.log) contain the counts and exceptions of Section 25.1. The walk tests include 11,808 short walks in orders 3 through 6, including 10,006 with repetitions and 11,740 with fewer retained edges than steps. The extensions reflected 5,260 cells. The coefficient norm checks cover every real function valued in \([-1,1]\) for each tested walk. There are also 96 examples with all the initial path colors deliberately owned, repaired with 240 disjoint cycles in total. These are construction checks on small examples.
* [bounds5.log](bounds5.log) reports the exact inequality checks for Sections 26–29. For positive exponentials the script takes the first 24 Taylor terms and bounds the remainder using a geometric ratio \(x/25\). It checks \(\log 2<.694\) by exponentiation, uses \(\pi<22/7\) for the angle loss, and bounds square roots on a rational grid by integer square roots. The inequalities, including the interval endpoints, are rerun by [audit_round5.py](audit_round5.py).
* The logs for the central tests and independent replay are linked in Section 30.2. The first two replay batches were run once the prime sweep had passed their upper limits. The third was run on the completed file. The audit compares counts, ranges and witness statistics across all three batches. The earlier rounds' audits have historical metadata checks. This round's audit reuses their data checks, verifies the theorem text against the local reference, checks all logged axiom reports and validates the current artifact list, links and equation numbering. It does not rerun the large sieves. See [round5_audit.log](round5_audit.log).

For Lean, the following rebuilds the dependency from source into a local cache. Start in the attempt directory.

```powershell
$here = "$PWD"
$cache = Join-Path $here 'leancheck5'
New-Item -ItemType Directory -Path $cache -Force | Out-Null
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
$env:LEAN_PATH = $cache
lake env lean -j1 "--root=$here" -o "$cache\Partial.olean" "$here\Partial.lean"
lake env lean -j1 "--root=$here" "$here\Grow.lean"
```

Both exited 0. The [rebuilt dependency reports](Partial.round5.log) agree with the 12 earlier reports. The [four new reports](Grow.lean.log) for `reflect_keep`, `insert_keep`, `extend_keep` and `grow_one` list only `propext`, `Classical.choice` and `Quot.sound`. The last lemma assumes the partial injections and strict lower bound on their total domain size. The cut estimates, entire iteration and existence of the near matching with the specified character bounds are paper arguments. No theorem here removes the remaining prime cases.

<a id="round6"></a>

## 32. Round 6. A proof for the intervening range

**Claim.** In the prime problem (3), put \(m=n-1,\ N=p-1,\ D=N-m,\ a=m/N,\ q=D/N\), as in Section 25.2. There is a solution whenever
\[
        m\ge65536,\qquad D\ge6146,\qquad .399\le a\le .955.       \tag{43}
\]
There is no upper bound on \(N\) in this assertion. Section 38 gives the case split for the original statement.

The argument below uses the partial matching of Section 25.2, its monotone extension, and the cycle plan of Section 25.3. The main difficulty is to find a partial matching for which the unused colors give enough directed edges across all the cuts needed in that plan. We measure their distribution by a **power sum of the absolute Fourier coefficients**. To bound it, use several copies of *all* the edges in unused colors. At each intermediate layer randomly pair as many arrivals with departures as possible. The resulting walks are short, the total charge at a vertex is explicit, and we can bound the cost of repeated vertices and colors without assuming any minimum degree. Only one walk at a time changes the matching.

A second useful point is that the set of columns is nearly uniform for characters. This bounds the variation of the outdegrees. It also lets us estimate the variation of the indegrees **on the actual columns** and sharpen the cut bound. Finally we grow paths with one common list of new colors in just one direction. In the other direction each path can use its own choices.

### 32.1. Notation

Use additive notation for the cyclic group \(H=\mathbb F_p^\times\), as in Section 25.2. Fix any \(m\) of the \(n\) rows. A near matching pairs those \(m\) rows with \(m\) distinct columns from \(B=[n]\) in group coordinates, with distinct colors. Write the pairs as \((x_i,b_i)\), \(1\le i\le m\), their colors as \(c_i=x_i+b_i\), and their row and column sets as \(X',B'\). Write \(F=H\setminus\{c_1,\ldots,c_m\}\), so \(|F|=D\). The directed graph has arc \(i\to j\) when \(x_i+b_j\in F\), of this color. It has no loops. In any row or column each color occurs at most once.

For nonprincipal characters \(\chi\) write
\[
 S_\chi=\sum_{f\in F}\chi(f),\qquad t_\chi=|S_\chi|/D,\qquad
 \lambda=\max_\chi t_\chi,\qquad T_v=\sum_\chi t_\chi^v .
\]
Throughout, these sums over \(\chi\) omit the principal character. Parseval gives \(T_2=a/q\), so \(0<\lambda\le1\). For an even integer \(r\ge6\) **choose a near matching minimizing \(T_r\)**. It exists by Section 3 and finiteness. We use two further parameters, an integer \(k\ge2\) for the number of layers and a real \(z\in[0,1]\) for a moment inequality.

## 33. Fourier estimates on the matched columns

Use normalized Fourier coefficients \(\widehat g(\chi)=N^{-1}\sum_{x\in H}g(x)\overline{\chi(x)}\) and normalized averages \(\mathbb E_A\) on nonempty sets \(A\). The subscript \(i\) denotes the uniform average over the \(m\) matched indices. Choose \(\eta\) such that
\[
  |\widehat{1_{B'}}(\chi)|\le\eta\quad(\chi\ne1).
\]
The following upper bound suffices, using natural logarithms:
\[
 \eta=\frac{\sqrt{N+1}\big[.46(\log((N+1)/2)+1.5)+.27\big]+1}{N}.
                                                               \tag{44}
\]
Indeed apply Section 16.1 to the shorter of \([n]\) and its complement \(-[N-n]\) in the prime field, and charge one more for the removed column. The shorter length is at most \(N/2\), at least 6145 in (43), and its character sum has the desired absolute value before that removal. The right side of (44) is decreasing for \(N\ge65536\), directly by differentiation.

Write \(R_i,S_i\) for the outdegree and indegree divided by \(D\), respectively, using \(S_i\) only for indices and \(S_\chi\) only for characters. For \(f\in F\) let \(e_f\) count the cells of color \(f\) in \(X'\times B'\), and put \(Z_f=e_f/m-a\). Then
\[
\begin{aligned}
 (\mathbb E_i (R_i-a)^2)^{1/2} &\le \rho=\eta/\sqrt q,\\
 (\mathbb E_i (S_i-a)^2)^{1/2} &\le \sigma(\lambda)
   =\min\{\lambda\sqrt q,\sqrt{aq\lambda^2+\eta a}\},\\
 (\mathbb E_F Z_f^2)^{1/2} &\le \epsilon=\eta/\sqrt a,\\
 \mathbb E_i R_i=\mathbb E_i S_i&=a+\mathbb E_F Z_f.
\end{aligned}                                                   \tag{45}
\]
The first and third lines are (34) with the present \(\eta\), restricting the sums of squares to \(X'\) and \(F\) respectively and dividing by the indicated normalizations. The proof of (34) uses only Parseval and the character bound for \(B'\). The last line counts all arcs.

Here is the second line, including the estimate needed later for cuts. For a row subset \(U\subseteq H\) of size \(uN\), put
\[
     g(b)=D^{-1}\sum_{x\in U}1_F(x+b)-u .
\]
It has mean zero. At a nonprincipal character its transform in absolute value is \(t_\chi|\widehat{1_U}(\chi)|\), by expanding the sum. Thus
\[
 \mathbb E_H g^2\le\lambda^2u(1-u),\qquad
 \sum_\chi|\widehat g(\chi)|\le\sqrt{(a/q)u(1-u)} .
\]
For the second inequality use Cauchy–Schwarz and \(T_2=a/q\). Expanding \(g\) against \(1_{B'}-a\) gives the first of the next two inequalities. Expanding \(g^2\) instead gives the second, since the sum of absolute Fourier coefficients of \(g^2\) is at most the square of the corresponding sum for \(g\).
\[
 \begin{aligned}
 |\mathbb E_H 1_{B'}g| &\le \eta\sqrt{(a/q)u(1-u)},\\
 \mathbb E_H 1_{B'}g^2 &\le (a\lambda^2+\eta a/q)u(1-u).
 \end{aligned}                                                  \tag{46}
\]
With \(U=X'\), \(g(b_i)=S_i-a\). Divide the better of the full and restricted second-moment bounds by \(a\) to get (45).

## 34. Comparing the minimum with short walks

### 34.1. A direction for measuring changes

Choose a phase \(\alpha_\chi\) of modulus one with \(\alpha_\chi S_\chi=|S_\chi|\), taking 1 for a zero sum. Define
\[
 \psi(h)=\frac{\sum_\chi t_\chi^{r-1}\Re(\alpha_\chi\chi(h))}{T_{r-1}},
 \qquad R=\mathbb E_F\psi=T_r/T_{r-1}.
\]
Thus \(-1\le\psi\le1,\ \mathbb E_H\psi=0,\ \mathbb E_i\psi(c_i)=-qR/a\). Put \(K(\lambda)=a/(q\lambda^2)\). For \(0\le z\le1\),
\[
  1-z\ \ge\ (K(\lambda)-1)\frac{z^{r-2}}{r-2}
                     \left(\frac{r-3}{r-2}\right)^{r-3}
       \quad\Longrightarrow\quad R\ge z\lambda .                \tag{47}
\]
Indeed set \(y_\chi=t_\chi/\lambda\). One term in \(\sum y_\chi^{r-1}(y_\chi-z)\) contributes \(1-z\). For all the other terms bound the negative contribution by \(y_\chi^2\) times the maximum of \(y^{r-3}(z-y)\) on \([0,1]\). That maximum is attained at \(y=(r-3)z/(r-2)\) and the remaining squares sum to \(K(\lambda)-1\). This proves (47).

For another near matching with unused set \(F'\) write
\[
   \Delta=\sum_{f\in F'}\psi(f)-\sum_{f\in F}\psi(f).
\]
If \(|F'\setminus F|\le l+1,\ 1\le l\le k\), then
\[
 0\le \Delta+
   \frac{2(r-1)}{D}(l+1)^2\,\frac{K(\lambda)^{1/(r-3)}}{\lambda}
   \left(1+\frac{2(k+1)N^{1/(r-2)}}{D\lambda}\right)^{r-2}.
                                                               \tag{48}
\]
To prove this, use Taylor's formula on \(\mathbb C=\mathbb R^2\) for \(|s|^r\) at \(s=S_\chi/D\). The increment has norm at most \(2(l+1)/D\). The largest eigenvalue of the Hessian is \(r(r-1)|s|^{r-2}\), also valid at zero. Sum the upper Taylor bounds over the characters. By minimality the change in \(T_r\) is nonnegative. The sum of the linear terms is \(rT_{r-1}\Delta/D\). After dividing by \(rT_{r-1}/D\), the quadratic remainder has factor
\[
 \frac{\sum_\chi(t_\chi+2(k+1)/D)^{r-2}}{T_{r-1}}
 \le \frac{T_{r-2}}{T_{r-1}}
      \left(1+\frac{2(k+1)N^{1/(r-2)}}{D\lambda}\right)^{r-2}.
\]
This is the triangle inequality in \(\ell^{r-2}\), with \(T_{r-2}^{1/(r-2)}\ge\lambda\). Hölder gives \(T_{r-2}\le T_2^{1/(r-3)}T_{r-1}^{(r-4)/(r-3)}\). Using \(T_{r-1}\ge\lambda^{r-1}\) proves (48).

### 34.2. Pairing the layers

Take \(k\) copies of every arc, one from layer \(j-1\) to layer \(j\) for each \(1\le j\le k\). At every intermediate vertex independently choose a uniform pairing of as many arriving arcs with departing arcs as possible. That is, inject the smaller list into the larger uniformly, with either convention in a tie. Follow these connections to partition the arc copies into walks of lengths \(1\le l\le k\). Do not include isolated vertices.

At index \(i\) there are exactly
\[
 kD(R_i+S_i)-(k-1)D\min(R_i,S_i)
       =kD\max(R_i,S_i)+D\min(R_i,S_i)                         \tag{49}
\]
vertex occurrences in the walks. Each connection joins two occurrences into one. This formula also covers zero degrees.

For a walk let \(V,W\) count unordered equal pairs among its vertex occurrences and among its colors, respectively. The following expectations are **of the sums over all walks**:
\[
 \mathbf E\sum V\le m\binom{k}{2},\qquad
 \mathbf E\sum W\le m\binom{k}{2}.                              \tag{50}
\]
For vertex pairs fix layers \(0\le i<j\le k\). Consecutive layers have different indices along a walk because the graph has no loops, leaving \(\binom{k}{2}\) possible layer pairs. For \(j-i\ge2\), expose the connections strictly before layer \(j-1\). For each arriving arc there, the history back to layer \(i\), if it exists, is determined. At its head \(v\) at most one departing arc goes to that earlier vertex. The probability of connection to the specified arc is \(1/\max(\deg^-(v),\deg^+(v))\) if it exists, including the possibility that the arrival is left unpaired. Summing over arrivals at \(v\) costs at most one, and then at most \(m\) over vertices. For a pair of arc layers \(1\le i<j\le k\), the earlier color is known by the same exposure, including when \(i=j-1\). There is at most one departure of this color. The identical count proves the second inequality. No independence between distinct walks is needed.

### 34.3. Testing one walk at a time

For **each walk separately, starting from the minimizing matching**, keep the first occurrence of every vertex. Retain the edges whose two occurrences were kept, taking only the first such edge of any given color. Delete the old pairs of the kept vertices and install the retained edges. Each retained vertex has at most one incoming and one outgoing edge and the installed colors are distinct members of \(F\), so the result is a partial rainbow matching. If \(w\) vertices were kept and \(e\) edges retained, Section 25.2 restores the prescribed \(m\) rows, preserving every color of this partial matching and adding \(w-e\) colors. At most \(w\le l+1\) old colors can have become unused. Thus (48) applies.

With \(v_i=1+\psi(c_i)\) and \(v(f)=1+\psi(f)\) we have
\[
 \Delta\le \sum_{\text{vertex occurrences }i} v_i
               -\sum_{\text{steps of color }f} v(f)+4V+2W .     \tag{51}
\]
Indeed the same inequality with sums only over kept vertices and retained edges needs no error term. All weights lie in \([0,2]\), and the two unused sets have the same size, so the constant shift by 1 cancels. At most \(2V+W\) steps were lost. In particular the reassignments caused by the extension do not require any bound on the number of columns they move.

## 35. The inequality bounding the largest character sum

Use the normalization \(1/(kmD)\) on the sum of (48) over the walks, then take expectation. The raw vertex and edge terms of (51), by (49), give
\[
 \mathbb E_i\big[(\max(R_i,S_i)+k^{-1}\min(R_i,S_i))v_i\big]
                -\mathbb E_F[(a+Z_f)v(f)] .
\]
For the maximum use the pointwise inequality
\[
 \max(R_i,S_i)v_i\le av_i+
   (R_i-a)+|R_i-a|+(S_i-a)+|S_i-a|.
\]
This follows by charging each positive excess twice. The two signed deviations have combined mean \(2\mathbb E_F Z_f\). Subtracting the edge term leaves the main term \(-R\), since \(a\mathbb E_i v_i=a-qR\) and \(a\mathbb E_F v(f)=a+aR\). The remaining signed edge term is \(\mathbb E_F Z_f(1-\psi(f))\), bounded above by \(\epsilon\sqrt{2(1-R)}\) by (45) and \((1-\psi)^2\le2(1-\psi)\). The absolute deviations cost at most \(\rho+\sigma(\lambda)\). The minimum term is bounded using
\[
 \mathbb E_i R_i v_i
   \le a-qR+\rho\sqrt{2(1-qR/a)},
\]
by \(v_i^2\le2v_i\). The error from (50) is at most \(3(k-1)/D\).

For the remainder of (48), \((l+1)^2\le(k+3)l\) for \(1\le l\le k\). The total length is \(kmD\,\mathbb E_i R_i\le kmD(a+\epsilon)\), by (45). Consequently
\[
\begin{split}
 R\le{}&\rho+\sigma(\lambda)+\epsilon\sqrt{2(1-R)}
   +\frac{a-qR+\rho\sqrt{2(1-qR/a)}}{k}+\frac{3(k-1)}{D}\\
 &+\frac{2(r-1)(k+3)(a+\epsilon)}{D}
   \frac{K(\lambda)^{1/(r-3)}}{\lambda}
   \left(1+\frac{2(k+1)N^{1/(r-2)}}{D\lambda}\right)^{r-2}.
\end{split}                                                     \tag{52}
\]
This is the main estimate of the proof.

To exclude \(\lambda\ge L>0\), it suffices to verify (47) using \(K(L)\), then show strict failure of (52) at \(\lambda=L,\ R=zL\). Indeed (47) then holds for the actual \(\lambda\). Divide (52) by \(\lambda\) and use \(R/\lambda\ge z\) on the left. On the right use \(R\ge zL\) and \(\lambda\ge L\), observing in particular that \(\sigma(\lambda)/\lambda\) is nonincreasing. The quantities \(1-R\) and \(1-qR/a\) are nonnegative by the definitions of the two averages. If \(zL>\min(1,a/q)\) there is already a contradiction. Section 37 checks (52) using rational bounds.

## 36. From the character estimates to the final assignment

### 36.1. Two cut bounds

For a set of \(xm\) matched indices, \(0<x<1\), count the arcs to the other indices and divide by \(Dxm\). For the forward orientation a lower bound is
\[
\begin{split}
 (1-x)\big(a-\min\{B_0(x),B_1(x)\}\big),\quad
 B_0(x)&=\lambda\sqrt{a^2+\frac{q}{x(1-x)}},\\
 B_1(x)&=\eta\sqrt{\frac{1/x-a}{q}}+
       \sqrt{\frac{1-ax}{1-x}\,a(\lambda^2+\eta/q)} .
\end{split}                                                     \tag{53}
\]
In the backward orientation replace \(x\) by \(1-x\) **only inside** the two \(B\)'s. This follows by counting the arcs out of the complementary set and changing the denominator.

The \(B_0\) bound is (36) since \((1-ax)(1-a+ax)=q+a^2 x(1-x)\). For \(B_1\), take the \(xm\) source rows for \(U\) in (46), so \(u=ax\). Write \(V\subseteq B'\) for the target columns and \(y=1-x\). The normalized count is \(ay+\mathbb E_H 1_V g/u\). Decompose \(1_V=y1_{B'}+(1_V-y1_{B'})\). The first term uses the mean bound of (46). The second is supported on \(B'\) and has mean square \(axy\), so use Cauchy–Schwarz and the restricted bound of (46). After division by \(u\) these errors sum to \(yB_1(x)\).

### 36.2. Starting the repairs

The table in Section 37 specifies deletion fractions \(r_f,r_b\) with \(r_f+r_b\le.48\). Apply the deletion procedure of Section 28.1 separately in each orientation. More explicitly, for the chosen threshold \(r_*\) delete any nonempty subset of size less than \(r_*m\) with fewer than \(hD\) outgoing arcs per vertex on average to the rest of the current graph. Repeat until there is none. The bound \(h\) holds in the full graph on \([r_*,2r_*]\). Thus in total fewer than \(r_*m\) vertices can have been removed, by the cut of their union the first time that threshold would be passed or attained. Each surviving nonempty set of size below \(r_*m\) now has the required bound inside the surviving graph.

Call an owner good if it survives both procedures. Fewer than \(.48m\) owners are bad. Choose a path \(0,i,j,0\) as in Section 25.3 with all three colors distinct and avoiding every bad owner's diagonal color. Here 0 represents the unmatched row at the start and the unmatched column at the end. For clarity, among the more than \(.52m\) possible first indices after the color test, at most \(m/3\) have \(x_i-b_0\) occurring at least three times in the list \(x_j-b_j\). Choose any other one. There are more than \(.04m\) choices of \(j\) after the remaining two color tests, and at most five further exclusions (one index, two equalities with the first color and at most two equalities of the last two colors).

Up to three path colors have owners outside that path. Each is good. We will put them in turn on disjoint simple directed cycles in colors \(F\). If the previous cycles have total length at most \(P\), at most \(P+5\) vertices other than the current owner and at most \(P+5\) colors must be avoided. These bounds include the path, all other pending owners, and all previously planned cycles. Only the **actual cycles** are reserved between searches. A vertex need not survive the other orientation’s deletion to be used as an interior vertex. The color exclusions include the colors of the path, even if some belong to \(F\). All graphs, palettes and owners are those of the original near matching.

### 36.3. Two ways to grow paths

From a good owner \(u\), reach at least \(.501m\) vertices in each direction. In a given direction start with \(S=\{u\}\) and maintain one simple rainbow path to each endpoint in \(S\), including the empty path. Below the deletion threshold grow in that direction's surviving subgraph and beyond it use the full graph. Old endpoints stay reached, so one may switch graphs at the threshold. New endpoints are outside \(S\), and all earlier vertices of each retained path belong to \(S\).

First grow **backward** with a common list of colors. For the first step choose \(\lceil p_*D\rceil\) allowed arcs at \(u\) with different endpoints and different colors, using the parameter \(p_*\) of Section 37. Reserve all these colors for this search. At each subsequent step choose one more new color and extend simultaneously to all possible new endpoints in it. Paths may skip steps. If the normalized cut is at least \(b\), and the combined number of excluded colors and vertices is at most \(cD\), at least \((b-c)D|S|\) arcs remain. Averaging over at most \(D\) colors gives at least \((b-c)|S|\) new endpoints, using injectivity for each color.

Next grow **forward**, forbidding every color selected in the backward search. At each reached endpoint we may use *all* outgoing arcs to new endpoints except for the forbidden vertices, the forbidden colors and the colors on its own path. If each source loses at most \(cD\) arcs, there are again at least \((b-c)D|S|\) arcs left. Each new endpoint receives at most \(\min(D,|S|)\) of them, by column injectivity and simplicity of the graph. Thus at least
\[
                 (b-c)\max(D,|S|)
\]
new endpoints can be added in this single step. For each, retain any one extension. This bound needs no common color for different paths.

The two sets intersect away from \(u\), since \(.002m>1\). Take a forward path to a common endpoint and return along the backward path. This is a rainbow closed walk with \(u\) occurring only at its ends. Erasing sections between repeated interior vertices yields a simple rainbow cycle through \(u\). Both paths are nonempty and there are no loops. After doing this for the required owners, install the path from 0 and all the cycles as in Section 25.3. The new colors are distinct and none has an unchanged owner. This gives the desired matching.

## 37. Exact certificate for (43)

All numbers in the next table except the layer count \(k\), the moment \(r\) and the final length column are **in thousandths**. Each density band includes both ends and starts at the previous upper end, with the first starting at .399. The \(L_{\max}\) column is the largest of the individual upper bounds found in that band. The checker uses the individual bounds in (53). The last column is the sum of the length budgets for all three cycles.

| Upper \(a\) | \(k\) | \(r\) | \(r_f\) | \(r_b\) | \(h\) | \(H_1\) | \(L_{\max}\) | Length |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|600|17|20|180|300|46|46|351|623|
|700|15|18|180|300|63|63|410|467|
|760|14|18|180|300|70|70|441|503|
|800|13|16|200|280|80|80|462|471|
|840|12|16|200|280|93|93|493|436|
|870|11|16|180|180|121|108|525|316|
|900|10|14|180|180|136|114|570|323|
|920|9|14|180|180|146|119|599|340|
|930|9|14|180|180|150|122|598|336|
|940|9|14|180|180|160|128|596|306|
|955|9|14|180|180|165|137|595|309|

[The rational checker](bounds6.py) and [its output](bounds6.log) certify this table. It has no external package dependencies. The following describes all the interval extensions used, so the check can also be independently reproduced.

### 37.1. Bounding the minimum

Subdivide into 556 closed intervals \([l,A]\) of width \(1/1000\). Use
\[
 q_0=1-A,\quad
 N_0=\max(65536/A,6146/(1-l)),\qquad
 D_0=\max(6146,65536q_0/A).
\]
These are lower bounds on \(q,N,D\), respectively. Here \(D_0\) is local to the interval. Bound (44) at \(N_0\), using an upper bound in hundredths for \(\log((N_0+1)/2)\) checked by a positive partial sum of 50 terms for the exponential.

For a trial \(L\) in thousandths take \(K_*=A/(q_0L^2)\). If \(K_*<1\), Parseval suffices. Otherwise find \(z\) in thousandths passing (47) with \(K_*\) and set \(R_0=zL\). Exclude \(R_0>1\) or \(q_0R_0>A\) immediately. In the remaining cases the right side of (52) at \(L,R_0\) is bounded above using
\[
 \rho_*=\eta/\sqrt{q_0},\quad
 \epsilon_*=\eta/\sqrt l,\quad
 \sigma_*=\min\{L\sqrt{1-l},\sqrt{A(1-l)L^2+\eta A}\}.
\]
Use \(A-q_0R_0\), \(1-q_0R_0/A\), \(A+\epsilon_*\), \(K_*\) and \(1/D_0\) in the other terms. For the one ratio involving the group size use
\[
  \frac{N^{1/(r-2)}}{D}
         \le \frac{(D_0/q_0)^{1/(r-2)}}{D_0},
\]
since \(N=D/q\) and \(1/(r-2)<1\). The total must be **strictly less** than \(R_0\). Binary searches merely choose parameters. The final inequalities are always checked. Upper root enclosures use integer powers and a rational grid of spacing \(10^{-8}\).

### 37.2. Checking every cut

For each orientation check the interval \([r_*,\max(2r_*,.501)]\) in pieces \([s,t]\) of width at most .005, with a boundary at .36 when it lies inside. Set \([u,v]=[s,t]\) forward and \([1-t,1-s]\) backward. Upper bounds on the two error terms in the parentheses of (53) are
\[
 L\sqrt{A^2+\frac{1-l}{\min(u(1-u),v(1-v))}},\qquad
 \eta\sqrt{\frac{1/u-l}{q_0}}
    +\sqrt{\frac{1-lv}{1-v}\,A(L^2+\eta/q_0)} .
\]
For the second use the increase of \((1-lx)/(1-x)\) with \(x\). Subtract the smaller upper bound from \(l\), check positivity and multiply by \(1-t\). The result is at least \(h\) up to .36, then at least \(H_1\). When these differ both deletion intervals end at .36, as required. This checks 69,435 cut intervals, covering the continuum of sizes.

### 37.3. Length budgets

Here \(A\) denotes the upper end of a whole band, \(M=A/(1-A)\), \(D_0=\max(6146,65536/M)\), so \(m/D\le M\) and \(D\ge D_0\). For the three successive cycles use \(p_* = .012,.009,.004\). Start \(P=0\). For each owner keep budgets \(G,J\) for the lengths of the backward and forward paths. Start \(G=1,J=0\). The initial batch of backward colors exists because \(h>p_*+(2P+11)/D_0\). The number of these colors is at most \(p_*D+1\).

During either search take as lower bound for \(b-c\) in Section 36.3
\[
          g=b-p_*-\frac{2P+11+G+J}{D_0}.                      \tag{54}
\]
Indeed there are at most \(P+5\) earlier vertices and \(P+5\) earlier colors to avoid. Besides the batch there have been at most \(G\) further colors selected backward, and each path forward has used at most \(J\) colors. This allowance covers a search ending early as well.

Let \(y\) be a lower bound for the reached fraction of \(m\). Use the following two recurrences, first completing the backward search.
* Backward starts at \(p_*/M\) and replaces \(y\) by \(y(1+g)\), increasing \(G\) by one.
* Forward starts at the lower bound 0 (the actual set already contains \(u\)) and replaces \(y\) by \(y+g\max(y,1/M)\), increasing \(J\) by one.

Both updates are increasing functions of \(y\). In each search first run to .36 with \(b=h\), then **restart the lower bound at exactly .36** and run to .501 with \(b=H_1\). If the actual set reaches a stage target early we can stop that stage and charge the entire budget allocated to it. Hence no update uses a stronger bound after passing its range. Round down the lower fractions on a grid of spacing \(10^{-10}\), check \(g>0\) at each step and add \(G+J\) to \(P\) only on completing both searches for this owner. The log lists all 33 pairs of budgets. Sections 32–37 prove (43).


### 37.4. A second certificate by convexity

[convex6.py](convex6.py) independently checks the moment estimate and the cut and growth inequalities, without importing the preceding implementation. It uses fixed affine choices of \(L\) and fixed \(z\) by bands (subdividing one band at .915), with parameters in its table `rows`. It rounds the lower bounds on \(N,D\) down to integers, uses a log bound in twentieths certified by 41 exponential terms and verifies root upper bounds by raising to integer powers. For the ratio in (52) it uses \(N_0^{1/(r-2)}/(q_0N_0)\). Here \(N_0\) is the rounded lower bound.

There is a short way to verify an entire interval of cuts. Use the two upper bounds of Section 37.2 at a **single point** \(w\) in place of \(u,v\). For the forward direction \(w=x\) and for the backward direction \(w=1-x\). To each bound add \(b/(1-x)\), where \(b\) is the desired cut bound. It suffices that the **same** resulting function is at most \(l\) at both ends of the interval and is convex on it.

* The first is convex since \(1/\sqrt{w(1-w)}\) is convex and nonnegative, and \(s\mapsto\sqrt{A^2+(1-l)s^2}\) is increasing and convex for \(s\ge0\).
* In the second, \(\sqrt{1/w-l}\) has second derivative of the sign of \(3-4lw\). The code uses this test only if \(Aw\le3/4\) throughout. The other variable factor \(\sqrt{(1-lw)/(1-w)}=\sqrt{l+(1-l)/(1-w)}\) is convex by differentiation. Finally \(b/(1-x)\) is convex.

This checker tests the two subintervals on either side of .36 for each orientation. It then checks the fixed length budgets with rational arithmetic **without** grid rounding, truncating the bound at each stage target. See [convex6.log](convex6.log). This gives an alternative numerical verification of (43) using the same mathematical estimates.

<a id="assembly6"></a>

## 38. Assembly for the original group and verification scope

**Theorem claimed.** Let \(n\) be a positive integer and \(G\) any group in which no element has order in \(\{2,\ldots,n+1\}\). Every \(n\)-element subset of \(G\) has a listing \(a_1,\ldots,a_n\) for which \(a_1,a_2^2,\ldots,a_n^n\) are pairwise distinct.

**Proof.** Apply Sections 2–4 and 9. Infinite-order elements can be ordered as in Section 2, and the identity or any infinite-order member leaves the needed spare position for processing finite nontrivial classes. Multiple finite generator classes are covered by the reservation and single-double construction of Sections 9.1–9.2. In one finite class, every prime divisor \(p\) of its order exceeds \(n+1\). A repeated coordinate modulo \(p\) is covered by Section 4. Otherwise a solution of (3) gives the required listing, since distinct products modulo \(p\) preclude equal powers in the class. Thus take any instance of (3).

Write \(N=p-1\), \(d=N-n\ge1\), \(D=d+1\), and \(m=n-1\). Use the following cases in order.

1. For \(n=1\) there is nothing to check. For \(2\le n\le16384\) use Sections 13–15.2. The first replay below covers all sizes and all primes in this step, including unbounded \(p>2n\) via integer gcds.
2. We now have \(n\ge16385\). If \(N\ge5n/2\), apply Section 16.1–16.3, using the elementary energy estimate at the start of Section 9B for \(N\ge40n\). If \(d\le6144\), use Sections 13–15.1, the gap restriction (16) and the second replay below. The test uses only \(p>16384\) here.
3. If \(q=D/N\le.045\), use Sections 25.2–26.3 and 28.1–28.2. For precision about their size assumptions, when \(q\le.0001\) and \(N\ge2^{56}\), the dense theorem of Sections 18.1 and 19–21 applies directly since \(n\ge.997N\). In the other cases with \(q\le.0001\) we have the required \(N<2^{56}\). For the other two rows of Section 26.3 and of Section 28.2, \(N\le D/l\) for the stated lower endpoint \(l>0\) is the only required upper bound. This step thus works without the separate argument in Section 22.
4. If \(n\le65536\) remains, it is enough by Section 8 to check \(p\equiv1\bmod8\). For this application the positions are exactly \([n]\). When \(n\le N/2\) they have no opposite pair, and when \(n>N/2\) the split argument in Section 8 applies. No auxiliary coset case from Section 8 is needed. Section 30, with its full replay below, covers every remaining pair. Indeed \(N<5n/2\) bounds the prime search by \(163841\), and the integer inequalities for the columns of the search are exactly (42).
5. Otherwise \(m\ge65536,\ D\ge6146,\ q>.045\) and \(N<5n/2\). Hence \(a=m/N>.4-1/N>.399\) and \(a<.955\). Apply (43).

The cases exhaust (3). This proves the stated group assertion, subject to the paper arguments and exact computations recorded here. The proof requires neither a general nonvanishing theorem for (7) nor any of the proposed rank criteria. In particular it does not assume that evidence from a finite selection of groups extends to larger groups.

### 38.1. Exact finite checks used in the proof

The following three verifications recompute the necessary tests. The historical searches for counterexamples, integer permanent matrices in Sections 6 and 10, and the count of the old outstanding range in Section 31 are not used as evidence for these three checks.

**Small sizes.** [full_small6.py](full_small6.py), with [small6.c](small6.c), computes the two necessary integer coefficients in Section 15.2 anew, compares every pair of gcds with [central_candidates.txt](central_candidates.txt), and uses [recheck_central.py](recheck_central.py) to verify the factorization and every witness in [central_witnesses.json](central_witnesses.json). The integer recurrences start at 1 and use factors \(1+iZ\) and \(1+i^2Z\). In row \(n\) of the compiled recurrence, indices above 8192 or below \(n-8192\) may be omitted. All queried indices are in this interval and each retained index \(j\ge1\) uses only \(j,j-1\) in the preceding row. The latter are within the propagated range or are initial zeros above the degree. Index 0 stays 1. In particular the upper middle index of the last odd row is retained. The Python code derives the prime products by trial division and performs the gcds on the returned integers.

The [new run](full_small6.log) matched 16,383 rows. There were 3,689 rows with a nontrivial near-prime gcd and one with a nontrivial residual above \(2n\). All 4,108 prime witnesses passed. In a complement witness it suffices to check all \(1\le j\le\lfloor d/2\rfloor\) at power 1 by (11). For a middle witness, (7) suffices at the certified unit power. A slower full-row Python implementation is available with `--portable`. It was compared with the compiled coefficients through 256 in this run.

**Short complements.** [full_gap6.py](full_gap6.py) covers \(1\le d\le6144\) in one procedure. Use \(j=r\) of Section 14. By (11) the index 1 is impossible, and by (16) it suffices to test the following indices
\[
  2\le j\le\lfloor d/2\rfloor,\qquad
  2(2j+(d\bmod2))\le d\quad\text{or}\quad 2j+(d\bmod2)=d
\]
with the last disjunction applying inside the index range. The gap restriction itself needs just the shape and endpoint coefficients of (15) and the unit-circle root count. The additional linear systems are unnecessary. The code uses the full monic product \(\prod_{i=1}^d(T+i)\), stored with increasing powers, so \(E_j\) is at offset \(d-j\). It computes the gcd in Section 25.1, including (12) for even centers, and strips primes through 16384. In this run every nontrivial residual was itself prime, as checked by trial division. For each such \(p\) the code recomputes the two coefficients modulo \(p\) at a power \(u\) prime to \(p-1\) and exhibits a nonzero one. This violates (11) at \(u\) or \(-u\). The power \(-u\) uses reversal of elementary coefficients and the nonzero leading product. No bound on the size of the candidate prime is assumed.

The [complete replay](full_gap6.log) checked **4,715,522** pairs. They comprise 4,709,381 indices in the short range, 3,071 even centers and 3,070 odd centers. All 25 residuals were resolved, with 8 witnesses at power 3, 14 at 5, 2 at 7 and 1 at 11. The earlier run through 2048 tested three further residuals at indices excluded by (16). This replay applies (16) over the whole range.

**All remaining sizes through 65,536.** [full_diagonal6.py](full_diagonal6.py) replays every nonempty prime interval using [diagonal5.py](diagonal5.py) and the exceptions in [diagonal5.txt](diagonal5.txt). Trial division checks the prime list. The original inequalities check the endpoints and adjacent integers. Each entire row is checked via the differential equation in Section 30.2 and the identity \(v=U^2\) to the required precision. This uniquely determines all queried coefficients since \(i+1\) is a unit at each degree \(i>0\) used. The zero positions must be exactly the exception set in each interval. All exceptions are then checked by separate monic product trees, at a middle index and a power coprime to \(p-1\). [The replay](full_diagonal6.log) passed 3,104 complete rows covering 59,911,908 pairs and all 867 exceptions. This supersedes the sampled whole-row verification in Section 30.2. The generator and differential check share the same underlying finite-field arithmetic library.

### 38.2. What is verified

[Flow.lean](Flow.lean) proves five deterministic results used in the new argument. The first two give (47) after normalizing by the maximum. In `weighted_mean` set the natural number to \(r-3\), set \(b=(r-3)z/(r-2)\), and note that the sum of squares off a maximizing index is \(K(\lambda)-1\). The other three prove the algebra of (49), the pointwise bound for the vertex charge in Section 35, and the bound by \(\min(D,|S|)\) times the number of destinations in the forward search. The last lemma takes the surviving arcs and their incidence hypotheses as inputs.

[check_lean6.ps1](check_lean6.ps1) rebuilt `Partial` locally and checked `OnePair`, `Grow`, `Middle`, `Shift`, `Absorb` and `Flow`. All seven commands returned success. The [combined reports](check_lean6.log) contain 45 `#print axioms` results, all using subsets of `propext`, `Classical.choice` and `Quot.sound`. For instance, `Partial.prime_reduction` takes a prime-block hypothesis, and the proof of (3) above is a mathematical argument. **None of these Lean reports is a kernel verification of the full conjecture.** The character estimates, layered random choices, probability arguments for the very dense case, algebraic arguments beyond the formalized lemmas, and overall case split still require paper review. The integer and finite-field programs run outside Lean.

[layers6.py](layers6.py) tests the walk construction in cyclic groups of orders 3 through 7, with \(2\le m\le\min(4,N-1)\), rows \(0,\ldots,m-1\) and columns \(0,\ldots,m\). It enumerates the 140 near matchings in these tests, 94 with unequal degrees somewhere, and all 35,638 choices of the pairings in three layers. Across 392,810 walks, 151,530 had a repeated vertex and 162,914 a repeated color. It verifies the incidence and collision counts, applies the actual extension and tests (51) simultaneously for all \([-1,1]\)-valued functions by taking the \(\ell^1\) norm of the coefficient difference. See [layers6.log](layers6.log). These examples test the constructions. Equations (49)–(51) for unrestricted orders were proved in Section 34.

### 38.3. Reproduction

Start in the attempt directory with Python assertions enabled. The two rational certificates use only the standard library. For the finite sweeps the local packages are as in Section 12, with one FLINT thread. The auxiliary C library uses the same local Clang and GMP setup as the earlier integer sieve. The following commands run sequentially. The full sweeps may take tens of minutes on a laptop.

```powershell
python -B -u .\bounds6.py
python -B -u .\convex6.py
.\build_small6.ps1
python -B -u .\full_small6.py
python -B -u .\full_gap6.py
python -B -u .\full_diagonal6.py 2 163841
python -B -u .\recheck6.py --examples
$report = Join-Path $PWD 'check_lean6.log'
.\check_lean6.ps1 | Tee-Object -FilePath $report
python -B -u .\audit_round6.py | Tee-Object -FilePath .\round6_audit.log
```

[recheck6.py](recheck6.py) reruns the numerical checks of Sections 16, 18–21, 26–28 and 32–37. The option shown also reruns the small examples for the dense matching, the layered paths, the support identity and the alternating determinant calculations. The [replay log](recheck6.log) records the comparisons. [audit_round6.py](audit_round6.py) checks the reference statement, Lean reports, finite counts, short-complement witnesses, lengths, file list and proof links. Its [audit log](round6_audit.log) is a check on the records. Use the individual commands above for the actual large computations.
