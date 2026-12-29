# Distinct indexed powers in arbitrary groups

**Theorem.** Let \(n\) be a positive integer and \(G\) any group with no element of order \(2,\ldots,n+1\). Every \(n\)-element subset has a listing \(a_1,\ldots,a_n\) such that \(a_1,a_2^2,\ldots,a_n^n\) are pairwise distinct.

This is the statement of [Problem 20.100](https://arxiv.org/pdf/1401.0300v52#page=177) and [Sun’s Conjecture 4.1](https://arxiv.org/pdf/1811.10503#page=14). The proof uses finite exact computations. Section and equation numbers are retained from the [corrected full manuscript](solution_38.md). The assembly in [§38](#assembly6) identifies the precise ranges. All case distinctions are mathematical arguments. The Lean files certify selected lemmas.

## 1. What the statement requires

The [reference statement](original.lean.txt) agrees with `FormalConjectures/Kourovka/20_100.lean` up to line endings. The import `FormalConjecturesUtil` supplies Mathlib and metadata. The group operations, `Finset`, `Fin`, `Function.Injective` and `orderOf` in the formula are standard. Mathlib's `GroupTheory/OrderOfElement.lean` defines the order as a minimal period, with zero for infinite order. The identity has order one.

An injection from `Fin n` into the \(n\)-element set \(A\) is a bijection onto \(A\). Equivalently assign distinct exponents from \([n]=\{1,\ldots,n\}\) to the members of \(A\), with distinct powers. Group exponents start at one. Matrix columns start at zero. The condition applies to **all** elements of \(G\), including powers of members of \(A\).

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

For a block of size two, \(P(1,t)=1+t\ne0\) because \(2\le t\le n\le p-2\). A block of size one requires no test.

### An additional restriction on candidate primes

Write \(p-1=2^v m\) with \(m\) odd. If \(b\mapsto b^{2^v}\) separates a block of positions, the block works for every set of labels. Repeated images of labels are covered by Section 4. Otherwise both sets project injectively into the cyclic subgroup of order \(m\). Embed that group into the multiplicative group of a field of characteristic two, choosing \(s\) with \(m\mid 2^s-1\) and using \(\mathbb F_{2^s}\). In characteristic two the permanent is the determinant, so the identity in Section 6 gives the required matching. This is the usual characteristic-two argument for odd cyclic groups, applied after projection. In particular a single-class counterexample with \(p\equiv3\pmod4\) requires \(p<2n+1\), since otherwise no two elements of \([n]\) are negatives of each other modulo \(p\).

## 7. Weighted determinants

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

[Shift.lean](Shift.lean) proves (1) over every commutative ring as `weighted`. It also proves how to discard repetitions, sort exponents with their signs, and use a linear system whose kernel has zero in the coordinate corresponding to \((1,2,\ldots,k)\). This coordinate of the determinant vector is \((\prod_i x_i)\Delta(x)\ne0\). See `rank_test` and [the axiom reports](Shift.lean.log). 

### 7.2. Two weights and a coefficient gap

Give \(s\) positions \(U\) weight 1 and the remaining positions \(V\) weight 0. In the order of the exponents on the right of (1), a 1 followed by a 0 repeats a shifted exponent. The only surviving word is \(0^{k-s}1^s\). Its exponent list consists of \(0,\ldots,k\) with \(k-s\) omitted. This determinant equals \(e_s(x)\Delta(x)\), where \(e_s\) is the elementary symmetric polynomial. To see this, expand the ordinary Vandermonde after appending a variable \(Z\) as the last row and compare the coefficient of \(Z^{k-s}\) with \(\Delta(x)\prod_i(Z-x_i)\). The assignments of exponents inside the two parts factor. Thus failure implies
\[
        e_s(x)\,P(U)\,P(V)=0. \tag{2}
\]
We cancelled the nonzero factor \(\Delta(x)\prod_{u\in U}u^{k-s}\), assuming the positions nonzero.

A second elementary fact will be useful. Let \(X\) be \(k\) distinct complex \(N\)-th roots of unity, with \(0<k<N\), and put \(d=N-k\). Then \(\prod_{x\in X}(1+xZ)\) has **no run of \(d\) zero coefficients** among indices \(1,\ldots,k\). Multiply by the corresponding polynomial for the complement, of degree \(d\) with constant term 1. The product is \(1-(-Z)^N\). The coefficient recurrence would propagate any such run forward to index \(k\), contradicting the nonzero leading coefficient.

## 8. Prime intervals when \(8\nmid p-1\)

We need only the positions \(B=[n]\).

We prove a permanent lemma first. Work in a cyclic group of order \(N=2^v m\), \(m\) odd, embedded as the complex \(N\)-th roots of unity. Call two elements opposite if one is the negative of the other. A fiber below is a coset of the order-\(2^v\) subgroup.

**Lemma.** If \(U\) contains at most two elements in each fiber and no opposite pair, \(P(U)\ne0\).

Work in \(\mathbb Z[\zeta_N]\) modulo a maximal ideal over 2. Such an ideal exists since the ring is free of positive finite rank over \(\mathbb Z\) and the quotient by 2 is a nonzero finite ring. The images of the roots are units. Two roots have the same image exactly when they are in the same fiber. Indeed, the \(2\)-power part reduces to 1, and a nonidentity root of odd order \(h\) cannot reduce to 1 since its geometric sum of length \(h\) is zero.

In each two-element fiber write the pair as \(x,y=x\theta\). The order \(L\) of \(\theta\) is a power of 2 at least 4. Then
\[
 \frac{2}{1-\theta}=1+\theta+\cdots+\theta^{L/2-1}
\]
is integral and reduces to zero. In particular \(2/(y-x)\) is integral and reduces to zero. In the permanent expansion group assignments by the unordered pair of exponents assigned to each pair of rows, keeping the exponents of all singleton rows fixed. Each two-row factor is \(x^i y^j+x^j y^i\). In the determinant it is \(x^i y^j-x^j y^i\), up to a sign for the whole group of assignments. After division by \(y-x\), the difference factor is integral and the sum factor has the same reduction, by the formula for \(2/(y-x)\). Consequently, for \(D\) the product of the within-pair differences, \(P(U)/D\) and \(\Delta(U)/D\) are integral and have equal reductions. Choose the row order consistently, or ignore overall signs in characteristic two. The latter quotient is a product of differences across distinct fibers, so it has nonzero reduction. This proves the lemma.

If \(8\nmid N=p-1\), every set without opposite pairs meets each fiber at most twice. Transport both sides to the complex \(N\)-th roots by a multiplicative group isomorphism. The element \(-1\) maps to \(-1\). When \(n\le N/2\), \([n]\) has no opposite pair and the permanent criterion applies. When \(n>N/2\), the interval contains one representative of every opposite pair and exactly \(b=n-N/2\) complete pairs. Put one element of each complete pair on each side of a split, then distribute the singletons. Every size \(b\le s\le n-b\) is possible, with both permanents nonzero. By (2) failure would give \(N-n+1\) consecutive zeros, contrary to Section 7.2.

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

By Sections 2–4 we can assume all elements belong to finite nontrivial classes and the labels in each class reduce injectively modulo the chosen prime dividing its order. Take a smallest class \(C\) of size \(k\). If there are two or more classes, \(2k\le n\). For \(k=1\) use the sole remaining position. For \(k=2\), reserve position \(1\) as in Section 5. The hole left by the other classes satisfies \(2\le t\le n\le p-2\). For two distinct nonzero projected labels \(x,y\), failure in both orders would imply \(x=ty\) and \(y=tx\), hence \(t^2=1\) in the field. The bounds on \(t\) exclude both \(1\) and \(-1\). This is the size-two calculation of Section 6. Different classes cannot collide by Section 2. In the rest of this argument suppose \(k\ge3\).

Choose \(p\) dividing the order for \(C\), and write \(p-1=2^v m\) with \(m\) odd. For positions and labels in \(\mathbb F_p^\times\) consider the levels
\[
                 z\longmapsto z^{2^j},\qquad 0\le j\le v.
\]
If the labels stay distinct through \(v\), the class can use any set of \(k\) positions. If the positions repeat in the final projection, apply Section 4 with the two sides interchanged. Otherwise both images lie in a cyclic group of odd order, where the characteristic-two argument of Section 6 applies.

Let \(j\ge1\) be the first level at which the labels repeat. If two positions of \([n]\) agree at level \(j-1\), reserve these two and any other positions needed to reserve \(k-1\) in total. Place all other classes on the complement with a spare position by Section 3. Whatever the hole, the \(k\) positions for \(C\) repeat at level \(j-1\) while the labels do not. Section 4 gives a solution.

Otherwise all \(n\) positions are distinct at level \(j-1\). At level \(j\) the collisions of positions form a matching on \([n]\), because squaring has fibers of size at most two. Choose \(k-1\) positions with no such collision, possible since a matching has an independent set of size at least \(\lceil n/2\rceil\). As before, place all other classes with one spare position. Adding that hole to the reserved positions creates **at most one colliding pair** at level \(j\). If there is none, the projected labels repeat and Section 4 applies. If there is one, apply Section 9.1 to the two sets at level \(j-1\) with squaring as \(\phi\). The first repetition among labels is necessarily a double. Distinct products at level \(j-1\) imply distinct products before projection. This proves the multiclass theorem.

In the one-class case use any prime divisor of the class order. A repeated label there is handled by Section 4, and otherwise (3) suffices. This finishes the equivalence. Even when only the one-class case is considered, the projection argument gives a useful necessary condition. In a failed prime block of size \(k\ge3\) both sides must first repeat at the **same** squaring level, and at that level **each side must have at least two double fibers**. The last assertion uses Section 9.1 in either orientation.

### Conditioning lemma for bad events

Suppose a finite family of events is given, together with a graph on them. Each event is independent of every collection of nonneighbors not including itself. Let its probability be at most its weight times the product of one minus each neighboring weight, with all weights \(x_j\) strictly between zero and one.

For completeness, induct on the size of the conditioning collection to bound the probability of each event, given avoidance of any other events, by its weight. First condition on avoidance of nonneighbors. Adding avoidance of the neighbors costs at most the inverse of their product of \(1-x_{j'}\), by revealing the neighbors one by one and using the inductive bounds for smaller collections. If there are no neighbors use independence. The same induction gives positivity of the conditioning probabilities, since every weight is less than one. Therefore with positive probability no event occurs.

## 9B. The energy estimate

Let \(X\) be as in (3). In the array \(xb\) with \(x\in X\), \(b\in[n]\), call the entries colors.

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

By Cauchy–Schwarz, the fraction of cells in any set of at most \(n\) colors is at most \((2/\sqrt n+1/n+4n/p)^{1/2}\).

## 13. A single middle minor

Let \(n\ge2\), \(m=\lfloor n/2\rfloor\) and \(t=n-m\). Both \(X\) and \(B\) are lists of \(n\) distinct nonzero elements of a field, indexed from 0. A matching is a bijection whose paired products are distinct. Write \(e_j\) for elementary symmetric functions and \(h_j\) for complete homogeneous symmetric functions, so
\[
 \prod_i(1+x_i Z)=\sum_j e_j(X)Z^j,\qquad
 \prod_i(1-x_i Z)^{-1}=\sum_{j\ge0}h_j(X)Z^j.
\]

**Theorem.** If there is no matching then
\[
 e_m(X)=e_t(X)=e_m(B)=e_t(B)=0. \tag{7}
\]
This is valid even in positive characteristic. 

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

Choose a generator \(g\) of \(\mathbb F_p^\times\) and a primitive complex \(N\)-th root \(\zeta\), and send \(g^a\) to \(\zeta^a\). For **every** \(q\) coprime to \(N\), any integral polynomial identity among the transported points reduces modulo \(p\) by \(\zeta\mapsto g^q\). Indeed \(p\nmid N\), and \(g^q\) has exact order \(N\), hence is a root of the reduction of \(\Phi_N\) by the factorization of \(Z^N-1\). This defines a ring map from \(\mathbb Z[\zeta]\).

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

[small6.c](small6.c) and [full_small6.py](full_small6.py) maintain, over the integers, the coefficients of
\[
 A_n(Z)=\prod_{i=1}^n(1+iZ),\qquad B_n(Z)=\prod_{i=1}^n(1+i^2Z).
\]
For each \(n\) multiply by the next linear factor with the coefficient indices decreasing, propagating the degrees described in Section 38.1. This is sufficient for every coefficient queried. Write \(a=[Z^m]A_n\). A failed instance requires \(p\mid a\).

* For \(n+1<p\le2n\), take the gcd of \(a\) with the product of all primes in this interval.
* For \(p>2n\), take the gcd of \(a\) with \([Z^{m+1}]A_n\) for odd \(n\), or with \([Z^m]B_n\) for even \(n\). The second choice uses squaring as in Section 13. Repeatedly divide out the gcd with the primorial of \(2n\) until coprime to it.

The [saved rows](central_candidates.txt) give \(n\), the bit length of \(a\), then the two residual integers in hexadecimal. All rows \(2\le n\le16384\) were computed. The last \(a\) has 121,672 bits. Exactly 3,689 rows have a nontrivial first residual. The second residual is 1 everywhere except \(n=46\), where it is 97. No upper bound on \(p\) was imposed.

[recheck_central.py](recheck_central.py) checks that the first residuals split completely into primes in the correct ranges, checks the one larger prime, and computes the coefficients for each surviving pair with modular polynomial products. In [central_witnesses.json](central_witnesses.json), a `middle` row specifies \(n,p\), the test name, \(q\), the index and a nonzero residue. A `complement` row specifies \(n,p\), the name, \(q=1\) and the maximum index through which all the coefficients in (11) are nonzero. The case of a zero maximum uses the empty range. All 4,108 pairs are covered.

| Reason for exclusion | Pairs |
|---|---:|
| Other middle coefficient at \(q=1\) | 636 |
| Middle coefficient at \(q=3\) | 41 |
| Middle coefficient at \(q=5\), including \((46,97)\) | 21 |
| Middle coefficient at \(q=7\) | 3 |
| Middle coefficient at \(q=11\) | 1 |
| Complementary interval at \(q=1\) | 3,406 |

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

For \(z=\omega^n\), the real part of \(\sum_{k=1}^K z^k/k\) is at least \(-1\). Indeed integrate \(z(1-(uz)^K)/(1-uz)\) from \(u=0\) to 1. The first term has real integral \(-\log|1-z|\ge-\log2\). The remainder in absolute value is at most \(1/((K+1)\sin(\pi n/p))\le1/n\), since \(|1-uz|\ge\sin(\pi n/p)\) on the segment and \(n<p/2\). Here the length is at least four, so \(\log 2+1/n<1\). The latter modulus inequality follows by squaring, or by minimizing the distance to the segment. Hence \(\sum_{k\le K}\sin^2(\pi nk/p)/k\le(H+1)/2\). By Cauchy–Schwarz,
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

First plan a three-cycle \(0,i,j,0\) with distinct colors outside \(F_3\). Among the more than \(n/2\) choices of \(i\ne0\) with \(C_{0i}\notin F_3\), take one for which \(x_i/b_0\) occurs at most twice among \(x_j/b_j\). For \(j\), at most \(2|F_3|+6<n\) choices are lost to forbidden colors, the three possible equalities or the two reserved indices.

Each planned color still held on the unchanged diagonal now has one owner in \(A_2\), since \(c_*\) was forbidden. Reserve these at most three indices. For each, plan a disjoint four-cycle by the local claim with \(k=2\), avoiding all other reserved or previously used indices and all colors planned so far. Reserve any new unchanged owners. They all belong to \(A_1\) because the new colors avoid \(F_2\). There are at most 12 such additional owners. Finally plan a disjoint four-cycle for each of these with \(k=1\), with the same exclusions. All the final new colors are absent on the old diagonal. At every stage the union of reserved and used indices and the number of planned colors are each at most \(3+3\cdot4+12\cdot4=63\). A new owner already on a planned cycle needs no action.

Performing these cycles gives a permutation. The remaining diagonal is injective since index 0 was changed. The planned colors are distinct and none has an unchanged owner. This proves the theorem. [check_core.py](check_core.py) also checked 92 smaller arrays with deliberately prescribed disjoint switches using all 63 indices, including all twelve final cycles. These examples check the bookkeeping, independently of the large-size argument.

## 17. The gap restriction

Keep the hypotheses of Section 14. Set \(Y=\mu_N\setminus X\), where \(\mu_N\) here denotes the group of roots of unity. Define
\[
 Q(Z)=\prod_{x\in X}(1-xZ),\quad H(Z)=\prod_{y\in Y}(1-yZ),\quad
 A(Z)=Q_{\le n-D}(Z)\,H(Z)=1+\sum_{k=D}^{N-D} a_k Z^k . \tag{15}
\]
The subscript truncates the polynomial. The displayed shape follows from \(QH=1-Z^N\) and the gap of \(Q\). Both endpoints \(a_D,a_{N-D}\) are nonzero, the first by \(e_D(X)\ne0\) and the last by reflection. They may be the same endpoint.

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

## 18. A dense matching theorem

Put \(w=\log_2N\). Throughout Sections 18–21 the three parts are separate copies, even when vertices in different parts have equal values.

### 18.1. The dense assertion and its application

Here is the version with **prescribed outputs** proved in Sections 19–21.

**Dense theorem.** Let \(G=\mathbb Z/N\mathbb Z\), \(N\ge2^{56}\), and let \(P_1,P_2,P_3\subseteq G\) have equal size \(n\ge .997N\). They can be partitioned across the three parts into triples \(x+y+z=0\) if and only if
\[
                \sum P_1+\sum P_2+\sum P_3=0 .                 \tag{19}
\]
Necessity follows by summing the triples. In the application \(P_1,P_2\) are the images of \(X,[n]\) under a group isomorphism from the multiplicative group of the field. Take \(P_3\) to have the required sum. Such a subset exists whenever \(1\le n<N\). The ordinary integer sums of \(n\) distinct representatives from \(0,\ldots,N-1\) fill an interval of length \(n(N-n)\ge N-1\), measured as the difference of its endpoints. Starting from \(0,1,\ldots,n-1\), add \(a\) to all entries and 1 more to the last \(b\), for any increment \(an+b\le n(N-n)\) with \(0\le b<n\). The negatives of the third coordinates now give distinct outputs.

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

Each adjusted bound \((1\pm\eta)M\) implies the claimed one. Every tail probability is less than \(e^{-6.5w}\). To check this, use the full \(M\) for the lower bounds and just \(\rho^jN\) in the upper-tail exponents for separated lists. Substitute \(w=56\), then use the increase of \(2^w/w\) and the decrease of \(1/N\). The endpoint checks are in [thresholds4.py](thresholds4.py). There are fewer than \(100(6N)^8<2^{9w}<e^{6.5w}\) tests, so all the properties hold simultaneously for some \(R\).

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
For the last two terms use (22) and check \(w=56\), then use the decrease of \((w+1)2^{-w}\) and \(w^{3/2}2^{-w/2}\). By \(-\log(1-u)\le u/(1-u)\), the product of one minus each neighboring weight exceeds \(e^{-1}>4/11\). Each event probability is therefore at most its weight times this product. The conditioning lemma after Section 9 applies, now with independence from any collection of nonneighbors since their seeds are disjoint from the event's seeds. There is a choice avoiding all events.

This supplies the required \(6k\) distinct reserved triples. Leave the rest of \(R\) alone and perform (23). Indeed the requested triples form a submatching of \(R\). In each part the release and replacement identities use precisely the vertices of that submatching together with the leftovers, each with multiplicity one. No vertex in a retained triple of \(R\) or in the retained partial matching can be used in these replacements. This proves the dense theorem, including for even \(N\). No subgroup or interval assumptions on the three dense sets were used.

## 25. Complements and monotone extension

### 25.1. Short complements

For \(n>16384\) and \(1\le d\le6144\), use (11), (12) and (16) as described in Section 38.1. Here \(n\bmod2=d\bmod2\) since \(p\) is odd. Write \(E_j=e_j(1,\ldots,d)\) over the integers. For \(2j<d\) take \(\gcd(E_j,E_{d-j})\) by applying (11) at \(1,-1\). For \(2j=d\) take the gcd of \(E_j\) with the left side of (12). Remove all prime factors through 16,384. Any admissible prime in a failure must divide the resulting integer for the fixed index \(j\).

### 25.2. Matching notation and preservation

After the first two cases of Section 38 we have \(n\ge16385,d\ge6145,N<5n/2\). Use additive notation for the cyclic group \(H=\mathbb F_p^\times\), identifying it abstractly with \(\mathbb Z/N\). The image \(B\) of \([n]\) is the column set, the label set \(X\) supplies the rows, and a color is a sum. We use the character estimate on the original interval. There is no upper bound on \(N\) except in the first small-\(q\) row, where Section 18.1 handles larger \(N\).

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

Plan each required owner's cycle in the original matching, avoiding the path and all other pending owners as vertices, and avoiding the path colors, previously planned cycle colors and previously planned cycle vertices. The resulting operations are performed simultaneously.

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

To check the table use \(q\) at the upper endpoint in \(U\), \(D_0\) in \(E_0\), and \(\log(32N)/D\le (w+5)\log(2)/D_0\). In the first row \(N<2^{56}\) by applying the dense theorem separately at larger sizes. In the other rows with lower endpoint \(l\), use \(N\le D/l,\ D_0/l\le 2^w\) and the decrease of \(\log(32D/l)/D\). The checks in [bounds5.py](bounds5.py) include \(E_0<1\) and use exponential series with a rational tail bound.

## 27. A Parseval estimate

Let \(B'\) consist of the matched columns. Suppose each nonprincipal character sum on \(B'\) has modulus at most \(\eta N\).

For any color set \(P\), let \(r_x(P)\) count the \(b\in B'\) with \(x+b\in P\). Let \(e_f\) count cells of color \(f\) on the \(m\) matched rows and \(m\) matched columns. Parseval gives
\[
 \begin{split}
 \sum_{x\in H}(r_x(P)-m|P|/N)^2&\le\eta^2 N^2 |P|(1-|P|/N),\\
 \sum_{f\in H}(e_f-a^2 N)^2&\le\eta^2 N^2\,a qN .
 \end{split} \tag{34}
\]
Indeed these are convolutions with \(B'\) or its negative. In the nonprincipal terms bound its transform by \(\eta N\), then use the squared norm of the centered indicator of \(P\) or of the matched rows.

## 28. From the character bound to short rainbow cycles

Use the near matching selected above. On the \(m\) indices put an arc \(i\to j\) if \(C_{ij}\in F\). There are no loops. A given color gives a partial injection in either direction. For nonempty \(S\) of size \(xm\), the number of arcs from \(S\) to its complement, **divided by \(D|S|\)**, in either orientation is at least
\[
 H_*(a,\lambda,x)=a(1-x)
 -\lambda\sqrt{(1-ax)(1-x)(1-a+ax)/x}. \tag{36}
\]

In fact for row and column subsets of sizes \(u,v\) the main term is \(Duv/N\) and the error is at most \(\lambda D\sqrt{u(1-u/N)v(1-v/N)}\), by character orthogonality and Cauchy–Schwarz as in (14). Take \(u=xm,v=(1-x)m\) or interchange them.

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

For the first stage the indicated number \(s_1\) of steps at unit scale has growth factor to the power \(s_1\) greater than \(2^w\), with \(w\) from Section 26.3. Therefore \(\lceil s_1T\rceil\) steps suffice to pass \(2rm\) if needed. Indeed \(N\le2^{wT}\), since in the last two rows \(N\le 2^w T\) and \(T\ge1\). For each subsequent interval the listed power of the growth factor exceeds the ratio of its endpoints. Stop a stage on passing its upper endpoint and skip stages already passed. The sum of the four listed step counts plus 1 is at most \(L_0\), so the rounded budget suffices. The two cycles, or fewer if fewer owners need them, complete the matching. This proves the small-palette case in Section 38.

## 30. Testing many sizes at once by series inversion

Fix a prime \(p\) and compute **all** the first middle tests (7) in a range of sizes by a single series inversion. Here we use \(s=\lfloor n/2\rfloor\), independent of the matching notation in the small-palette case and the direct range restrictions.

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

For a size interval \([n_0,n_1]\) beyond Section 15.2, it suffices to enumerate primes \(p\equiv1\bmod8\) up to \(\lfloor5n_1/2\rfloor+1\). By Sections 16, 25–26 and 28 the inclusive size interval for each prime is
\[
 \max(n_0,\lfloor 2N/5\rfloor+1)
 \ \le n\le\
 \min\big(n_1,N-6145,\lfloor(191N+199)/200\rfloor\big). \tag{42}
\]
The last term uses the strict inequality \(200(N-n+1)>9N\). Empty intervals are skipped. The base tests are exact polynomial computations in prime fields. Each row of [diagonal5.txt](diagonal5.txt) records \(n,p,u,j,v\), meaning that the first test at power 1 vanished but the coefficient \(e_j(1^u,\ldots,n^u)\) equals \(v\ne0\bmod p\) for an allowed power \(u\) and a middle index \(j\).

A check of every row without series logarithms uses
\[
 U(0)=1,\qquad (zU^2)'(1-zU)=(zU)'.
\]
In degree \(i>0\) the coefficient of \(U_i\) in the difference is \(i+1\), so induction determines all coefficients used. The full replay is specified in Section 38.1.

<a id="round6"></a>

## 32. The intervening range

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

**Theorem.** Let \(n\) be a positive integer and \(G\) any group in which no element has order in \(\{2,\ldots,n+1\}\). Every \(n\)-element subset of \(G\) has a listing \(a_1,\ldots,a_n\) for which \(a_1,a_2^2,\ldots,a_n^n\) are pairwise distinct.

**Proof.** Apply Sections 2–4 and 9. Infinite-order elements can be ordered as in Section 2, and the identity or any infinite-order member leaves the needed spare position for processing finite nontrivial classes. Multiple finite generator classes are covered by the reservation and single-double construction of Sections 9.1–9.2. In one finite class, every prime divisor \(p\) of its order exceeds \(n+1\). A repeated coordinate modulo \(p\) is covered by Section 4. Otherwise a solution of (3) gives the required listing, since distinct products modulo \(p\) preclude equal powers in the class. Thus take any instance of (3).

Write \(N=p-1\), \(d=N-n\ge1\), \(D=d+1\), and \(m=n-1\). Use the following cases in order.

1. For \(n=1\) there is nothing to check. For \(2\le n\le16384\) use Sections 13–15.2. The first replay below covers all sizes and all primes in this step, including unbounded \(p>2n\) via integer gcds.
2. We now have \(n\ge16385\). If \(N\ge5n/2\), apply Section 16.1–16.3, using the elementary energy estimate at the start of Section 9B for \(N\ge40n\). If \(d\le6144\), use Sections 13–15.1, the gap restriction (16) and the second replay below. The test uses only \(p>16384\) here.
3. If \(q=D/N\le.045\), use Sections 25.2–26.3 and 28.1–28.2. For precision about their size assumptions, when \(q\le.0001\) and \(N\ge2^{56}\), the dense theorem of Sections 18.1 and 19–21 applies directly since \(n\ge.997N\). In the other cases with \(q\le.0001\) we have the required \(N<2^{56}\). For the other two rows of Section 26.3 and of Section 28.2, \(N\le D/l\) for the stated lower endpoint \(l>0\) is the only required upper bound. 
4. If \(n\le65536\) remains, it is enough by Section 8 to check \(p\equiv1\bmod8\). For this application the positions are exactly \([n]\). When \(n\le N/2\) they have no opposite pair, and when \(n>N/2\) the split argument in Section 8 applies. Section 30, with its full replay below, covers every remaining pair. Indeed \(N<5n/2\) bounds the prime search by \(163841\), and the integer inequalities for the columns of the search are exactly (42).
5. Otherwise \(m\ge65536,\ D\ge6146,\ q>.045\) and \(N<5n/2\). Hence \(a=m/N>.4-1/N>.399\) and \(a<.955\). Apply (43).

The cases exhaust (3). This proves the stated group assertion, subject to the paper arguments and exact computations recorded here. The proof requires neither a general nonvanishing theorem for (7) nor any of the proposed rank criteria.

### 38.1. Exact finite checks used in the proof

These three verifications recompute the required finite tests.

**Small sizes.** [full_small6.py](full_small6.py), with [small6.c](small6.c), computes the two necessary integer coefficients in Section 15.2 anew, compares every pair of gcds with [central_candidates.txt](central_candidates.txt), and uses [recheck_central.py](recheck_central.py) to verify the factorization and every witness in [central_witnesses.json](central_witnesses.json). The integer recurrences start at 1 and use factors \(1+iZ\) and \(1+i^2Z\). In row \(n\) of the compiled recurrence, indices above 8192 or below \(n-8192\) may be omitted. All queried indices are in this interval and each retained index \(j\ge1\) uses only \(j,j-1\) in the preceding row. The latter are within the propagated range or are initial zeros above the degree. Index 0 stays 1. In particular the upper middle index of the last odd row is retained. The Python code derives the prime products by trial division and performs the gcds on the returned integers.

The [new run](full_small6.log) matched 16,383 rows. There were 3,689 rows with a nontrivial near-prime gcd and one with a nontrivial residual above \(2n\). All 4,108 prime witnesses passed. In a complement witness it suffices to check all \(1\le j\le\lfloor d/2\rfloor\) at power 1 by (11). For a middle witness, (7) suffices at the certified unit power. A slower full-row Python implementation is available with `--portable`. It was compared with the compiled coefficients through 256 in this run.

**Short complements.** [full_gap6.py](full_gap6.py) covers \(1\le d\le6144\) in one procedure. Use \(j=r\) of Section 14. By (11) the index 1 is impossible, and by (16) it suffices to test the following indices
\[
  2\le j\le\lfloor d/2\rfloor,\qquad
  2(2j+(d\bmod2))\le d\quad\text{or}\quad 2j+(d\bmod2)=d
\]
with the last disjunction applying inside the index range. The gap restriction itself needs just the shape and endpoint coefficients of (15) and the unit-circle root count. The coefficient tests (11) and (12) still use (8)–(10). The further systems studied in the longer research text are unnecessary. The code uses the full monic product \(\prod_{i=1}^d(T+i)\), stored with increasing powers, so \(E_j\) is at offset \(d-j\). It computes the gcd in Section 25.1, including (12) for even centers, and strips primes through 16384. In this run every nontrivial residual was itself prime, as checked by trial division. For each such \(p\) the code recomputes the two coefficients modulo \(p\) at a power \(u\) prime to \(p-1\) and exhibits a nonzero one. This violates (11) at \(u\) or \(-u\). The power \(-u\) uses reversal of elementary coefficients and the nonzero leading product. No bound on the size of the candidate prime is assumed.

The [complete replay](full_gap6.log) checked **4,715,522** pairs. They comprise 4,709,381 indices in the short range, 3,071 even centers and 3,070 odd centers. All 25 residuals were resolved, with 8 witnesses at power 3, 14 at 5, 2 at 7 and 1 at 11. This replay applies (16) over the whole range.

**All remaining sizes through 65,536.** [full_diagonal6.py](full_diagonal6.py) replays every nonempty prime interval using [diagonal5.py](diagonal5.py) and the exceptions in [diagonal5.txt](diagonal5.txt). Trial division checks the prime list. The original inequalities check the endpoints and adjacent integers. Each entire row is checked via the differential equation in Section 30.2 and the identity \(v=U^2\) to the required precision. This uniquely determines all queried coefficients since \(i+1\) is a unit at each degree \(i>0\) used. The zero positions must be exactly the exception set in each interval. All exceptions are then checked by separate monic product trees, at a middle index and a power coprime to \(p-1\). [The replay](full_diagonal6.log) passed 3,104 complete rows covering 59,911,908 pairs and all 867 exceptions. The generator and differential check share the same underlying finite-field arithmetic library.

### 38.2. What is verified

[Flow.lean](Flow.lean) proves five deterministic results used in the new argument. The first two give the deterministic inequality in (47) after normalizing by the maximum. In `weighted_mean` set the natural number to \(r-3\), set \(b=(r-3)z/(r-2)\), and note that the sum of squares off a maximizing index is \(K(\lambda)-1\). The other three prove the algebra of (49), the pointwise bound for the vertex charge in Section 35, and the bound by \(\min(D,|S|)\) times the number of destinations in the forward search. The last lemma takes the surviving arcs and their incidence hypotheses as inputs.

### Reproduction and scope

Seven Lean modules establish the auxiliary results cited here. The eighth module, [Sections.lean](Sections.lean), concerns the supplementary half-order argument. The last-block hypothesis in `Partial.prime_reduction` is an input. This is a paper proof with external exact arithmetic. It has no end-to-end Lean proof. The [reproduction guide](README.md) gives the numerical and kernel checks.
