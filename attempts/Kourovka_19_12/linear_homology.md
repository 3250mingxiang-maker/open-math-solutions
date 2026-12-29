# Semisimple projective rank-one multipliers in every special linear group

**Round 2 theorem (paper argument).** Let \(n\ge3\). In \(\mathrm{PSL}_n(q)\), suppose a lift of the multiplier is a scalar times the identity plus a matrix of rank one. Then the original inequality holds for every conjugation-invariant subset, with no bound on the field or rank.

The case with just one eigenvalue is [the transvection theorem](linear_transvection.md), since the scalar belongs to the center of \(\mathrm{SL}\). In the other case the multiplier has representative
\[
                  c\,\mathrm{diag}(\beta,1,\ldots,1),\qquad
                 \beta=c^{-n}\ne1 .
\]
This is a projective homology. Here \(q\ge3\). We will match two lists of rational canonical forms, using a tree of lists of invariant factors. The proof allows both splitting under passage to special linear classes and identifications under scalar multiplication.

## 1. Two determinant slices and their weights

Use matrices of determinant 1 on the left and of determinant \(\beta\) on the right. On the right multiply by \(c\) when mapping to the projective group. It suffices to find a matching of projective classes on which representatives in the two slices can have difference of rank one. Indeed if those representatives are \(x,y\), the matrix \(x^{-1}y\) differs from the identity by rank one and has determinant \(\beta\). Its two distinct eigenvalues make it conjugate to \(\mathrm{diag}(\beta,1,\ldots,1)\). The full linear centralizer has arbitrary determinant, so the conjugacy is also special linear. Thus the ordinary arrow \(X\to Y\), meaning \(Y\subseteq XC\), is obtained. All these arrows are preserved by the full linear group.

For a monic polynomial \(P\) with nonzero constant over \(\mathbb F_q\), put \(\Delta(P)=(-1)^{\deg P}P(0)\). Use full linear labels
\[
                \mathcal P=(P_1,P_2,\ldots,P_s),\qquad
            P_{i+1}\mid P_i,\quad \deg P_i>0,\quad
                       \sum \deg P_i=n .
\]
These are the invariant factors in decreasing order. Their determinant is the product of the \(\Delta(P_i)\). Write \(Z=\{z\in\mathbb F_q^\times:z^n=1\}\), of order \(z_0\). Scaling by \(z\in Z\) acts on each polynomial by \(P(X)\mapsto z^{\deg P}P(X/z)\).

We need the following weight \(w(\mathcal P)\). If the \(Z\)-orbit of this label has \(b\) distinct full labels, and their union maps to \(a\) projective conjugacy classes, give **each** label in the orbit weight \(z_0 a/b\). A transportation between the two determinant slices with these row and column weights on rank-one edges suffices. In fact project a transport to pairs of orbits and divide by \(z_0\). The resulting margins are the numbers of projective classes in each orbit. For every positive entry pick any witnessed edge over that pair and average it over conjugation by \(\mathrm{GL}_n(q)\). Each marginal becomes uniform within its orbit because the full group is transitive there. Summing the averages weighted by the entries gives a matrix with every row and column sum one on actual projective vertices. This implies Hall's condition by summing the rows of any subset.

Here are three features of the weights.

1. They are positive integers. If \(e\) is the gcd of \(q-1\) and all the elementary-divisor exponents, there are \(e\) special linear classes inside the full label. Equivalently \(e\) is the largest divisor of \(q-1\) for which every \(P_i\) is an \(e\)-th power. Indeed the centralizer determinant subgroup is \((\mathbb F_q^\times)^e\). For a primary module with irreducible \(P\), filter by powers of \(P\). On each layer over the residue field, the primary centralizer acts by block triangular matrices ordered by chain lengths. A homomorphism from a shorter to a longer chain is divisible by the power of \(P\) given by the length difference. Thus the diagonal block on the multiplicity space of chains of length \(j\) is repeated on exactly \(j\) layers. Its determinant contributes the \(j\)-th power of a field norm. Arbitrary invertible multiplicity blocks lift to automorphisms, and finite-field norms are onto. This proves the assertion by taking the product over primaries.
2. Let \(H\le Z\) be the scalar stabilizer of the full label and \(h=|H|\). It acts on those \(e\) classes by translations in the cyclic determinant quotient. If the translation image has order \(v\), then
\[
                        w=h e/v .
\]
Indeed \(b=z_0/h\) and \(a=e/v\). The order \(v\) depends only on \(e,h\) and the degrees of the invariant factors. For a stabilizing scalar, use the companion power basis on each cyclic summand. The map multiplying the successive basis vectors by \(1,z,\ldots,z^{d-1}\), \(d=\deg P_i\), conjugates that companion to its scalar multiple because the polynomial is stable. Its determinant, or the inverse determinant if the conjugacy is reversed, determines the translation. In particular \(e,h\) and the degrees determine \(w\).
3. For **each** invariant factor of degree \(d\), one has \(he\mid d\). Its monic \(e\)-th root is fixed by \(H\), by uniqueness of the monic root. Its nonzero constant term gives \(h\mid d/e\). Consequently \(1\le w\le d\).

## 2. The tree and its edges

Group the labels into nodes according to their entire tail \(R=(P_2,\ldots,P_s)\). Allow the empty tail. Put \(r=\deg P_2\) (zero if empty), \(b=n-\sum_{P\in R}\deg P\), and use \(P_2=1\) for the empty tail. The nodes have \(b\ge r\). Include combinatorially possible tails even when a determinant condition leaves no matrix at that node. The parent is obtained by removing the first polynomial of the tail. There is a single root, the empty tail.

Within a node every left label and every right label are joined. Use direct sums of companions, identical except for the first companion, which differs only in its last column. A node with \(b>r\) has **equal total weights on the two sides**. To see this, write \(P_1=P_2 L\) with \(L\) monic of degree \(b-r>0\). Only the prescribed nonzero constant of \(L\) changes between sides, by a factor \(\beta\).

For any divisors \(e_0,h_0\) of \(z_0\), impose simultaneously \(e_0\mid e,\ h_0\mid h\). The tail already has to satisfy the corresponding power and scalar invariance conditions. If it does, one needs just
\[
                         L(X)=J(X^{h_0})^{e_0}
\]
for monic \(J\) of degree \((b-r)/(h_0e_0)\). Indeed the divisibility condition for a power is checked prime by prime in the polynomial ring, and the monic root is invariant under the unique scalar subgroup of order \(h_0\). Invariance with nonzero constant means that only exponents divisible by \(h_0\) occur. If the indicated degree is nonintegral there are no choices. Otherwise the choice of the constant of \(J\) has the same count on the two sides, since \(\beta=c^{-n}\) is an \(e_0\)-th power. All other coefficients are free. Inverting the divisibility counts over the two divisor lattices gives the same counts for exact \(e,h\), proving the weight assertion by §1. Here \(e\mid z_0\) follows from \(e\mid n\).

A node with \(b=r\) is a leaf, with only the possible top \(P_1=P_2\). It can be occupied on at most one side. These leaves are the only sources of imbalance.

A child of \(R\) has tail \((A,R)\), where \(P_2\mid A,\ \deg A=d\ge1,\ 2d\le b\). Write \(l=b-d\). **Every label in that child is joined to every opposite-side parent label with top divisible by \(A\).** To see this take the child with cyclic summands of polynomials \(P,A\) of degrees \(l,d\), and the frozen tail \(R\). For the parent top \(A Q\) of degree \(b\), change only the last column on the \(P\)-summand. If \(u\) and \(w\) are the two cyclic generators, set the new matrix \(y\) to satisfy \(Q(y)u=w\). This determines the last column since \(Q\) is monic of degree \(l\). It makes \(u\) cyclic on the sum, with polynomial \(AQ\), preserving all other summands. The column has changed since the determinants differ. The same construction works with the slices reversed. No coprimality condition between \(A\) and \(Q\) is needed.

## 3. Capacity for transfers to the parent

At each node process all children first, matching internally across the two sides as much as possible. The remaining excess on one side at a child is the absolute difference of the two subtree totals. We show how to assign that excess to still available opposite-side parent labels, simultaneously for all children. Only the leaf weights on the side of the excess need to be counted, by the balance proved in §2. In particular there is no multiplication of the required capacity by the depth of a subtree.

For each child \((A,R)\), take parent tops \(A Q\) with \(Q\) **irreducible** of degree \(l=b-d\) and with the required determinant. Let \(I_q(l)\) be the minimum number of monic irreducibles of degree \(l\) with a prescribed nonzero determinant. The norm fibers in \(\mathbb F_{q^l}^\times\) have size \(1+q+\cdots+q^{l-1}\). Removing elements in proper subfields and dividing by \(l\) gives
\[
       I_q(1)=1,\qquad I_q(2)\ge\lceil(q-1)/2\rceil,\qquad
       I_q(l)\ge q^{l-1}/l\quad(l\ge3).
\]
For degree two the ground field removes at most two elements. For \(l\ge3\) the sum of the orders of all possible proper subfields is at most \(\sum_{i=1}^{\lfloor l/2\rfloor}q^i\).

### 3.1 The case \(l>d\)

Here \(Q\) is the unique irreducible factor of the top of degree greater than \(b/2\), so all child choices of this kind are disjoint. They are disjoint also from the choices with \(l=d\).

A possible imbalanced leaf below this child has labels
\[
                      (B_1,\ldots,B_k,A,R),\qquad
          B_1=B_2,\quad A\mid B_k\mid\cdots\mid B_2\mid B_1 ,
\]
with \(k\ge2\), \(\sum\deg B_i=l\). The weight is at most \(d\) by the presence of \(A\). For a given nonincreasing list of degrees with largest degree \(a\) repeated, the successive monic quotients over \(A\) allow at most \(q^{a-d}\) choices, since their degrees telescope. Also \(a\le\lfloor l/2\rfloor\). The number of such lists is at most \(p_*(l)\), the number of partitions of \(l\) without a part 1, by transposition of partitions. Thus the needed capacity is at most
\[
              d\, p_*(l) q^{\lfloor l/2\rfloor-d}
                \ \le\ p_*(l) q^{\lfloor l/2\rfloor-1}.
\]
If \(l=2\) this is one, as required. For \(l\ge3\) it is at most \(q^{l-1}/l\), by
\[
                           l p_*(l)\le3^{\lceil l/2\rceil}.             \tag{1}
\]

For completeness, (1) is a small elementary estimate. At \(t=2/3\) the logarithm of \(\prod_{j\ge2}(1-t^j)^{-1}\) is at most \(\sum_{j\ge2}t^j/(1-t^2)=12/5\), so \(p_*(l)<12(3/2)^l\). For \(l\ge48\) we have \(12l(\sqrt3/2)^l<1\) by squaring at 48 and taking consecutive ratios. Below 48 one may verify the following integer recurrence, also in [check_linear_tree.py](check_linear_tree.py).

```python
p = [1]+[0]*47
for j in range(2,48):
    for i in range(j,48):
        p[i] += p[i-j]
assert all(i*p[i] <= 3**((i+1)//2) for i in range(2,48))
```

The available parent labels have weight at least one each, proving the required bound.

### 3.2 The case \(l=d\)

The child itself is a leaf, so its demand is at most \(d\). A parent top of degree \(2d\) has at most two candidate irreducible factors of degree \(d\), hence belongs to at most two lists. If the parent tail is nonempty it belongs to at most one. Indeed a double use would require \(A,Q\) distinct irreducibles both divisible by \(P_2\). If \(d=1\) the parent tail is nonempty since \(n\ge3\), and weight one suffices.

For \(d\ge4,\ q\ge4\), \(q^{d-1}/d\ge2d\), starting at \(d=4\). For \(d=3,\ q\ge4\) the ceiling of \(q^2/3\) is at least six. Thus every leaf may use half a unit from each candidate if necessary. If \(q=3\) then \(n\) is odd since \(\beta\ne1\), so \(e=h=1\), and the parent cannot be the root in this equal-degree case. A single candidate always suffices.

It remains to consider \(d=2,\ q\ge4\). With a nonempty parent tail the bound \(I_q(2)\ge2\) suffices. At the root \(n=4\). For even \(q\), \(e=h=1\), so half the available capacity suffices. For odd \(q\ge9\), there are at least four candidates. The case \(q=5\) would give \(\beta=1\). When \(q=7\), a double use on one side would require \(\Delta(A)^2=\Delta(Q)^2\), each the determinant on the child side. The parent determinant is \(\Delta(A)\Delta(Q)\), hence the ratio of the two slice determinants is \(1\) or \(-1\). This is impossible since \(\beta\) is a nontrivial fourth power in the group of order six. This exhausts the cases.

## 4. Finishing the transport

The capacity argument works separately for each side of the parent. Allocate the excess from a child arbitrarily among the indicated candidates within the capacities just proved. All its residual labels can use all these candidates. At the parent match the remaining mass on opposite sides internally using the complete bipartite relation there, sending any excess up one level. This constructs the transport by induction from the leaves. The total weights are equal at the root when summed over the entire tree, since multiplication by \(c\) identifies the right slice with the left, compatibly with conjugation and central scaling. Thus no residual mass remains. Project the transport as in §1 to obtain the desired class matching.

The scalar restriction \(\beta=c^{-n}\) was used in the internal balance, and the distinct determinants in the rank-one constructions. The proof is uniform in dimension and field. It makes no assertion for multipliers whose distance from all scalars is greater than one.
