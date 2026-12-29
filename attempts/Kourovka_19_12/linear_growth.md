# Conjugacy expansion in high-dimensional projective special linear groups

**Round 4 theorem, paper argument for review.** There is an absolute \(n_0\) such that for every \(n\ge n_0\) and every prime power \(q\), \({\rm PSL}_n(q)\) is conjugacy-expansive. The result includes all targets, with no splitting, determinant or reality restriction. No effective \(n_0\) is given. Combined with the earlier [fixed-dimension result](type_A.md), it leaves only finitely many projective special linear groups in this family. It does not settle the other classical families.

Write \(m(x)\) for the degree of the minimal polynomial, \(f(x)\) for the number of nonconstant invariant factors, and
\[
 s(x)=n-f(x)=\min_{\lambda\in\overline{\mathbb F}_q}{\rm rank}(x-\lambda I).
\]
Indeed \(f(x)\) is the largest geometric eigenspace dimension by the divisibility chain. All three numbers are unchanged by inversion or nonzero scaling. Unless qualified, similarity, determinants and invariant factors are over the ground field. A **label** is a full linear similarity class.

Suppose that there is a sequence of failures with \(n\to\infty\). Write \(C\) for the offending target and \(g\) for one special linear lift. Put \(r=s(g)\). We treat the possibilities after subsequences.

* If \(r/n\) is bounded below by a positive constant, use §§1–4. The argument works with actual special linear classes, even if the target splits.
* Otherwise we can take \(r/n\to0\). The unique largest eigenspace then has rational eigenvalue \(c\), since all its Frobenius conjugates have equal dimension. Write \(g=cD\), with \({\rm rank}(D-I)=r\). If \(r\) is bounded, use [linear_transport.md](linear_transport.md) for \(r\ge3\), [rank two](linear_rank_two.md), [rank one](linear_homology.md) and the identity case. If \(D\) is unipotent use [linear_unipotent.md](linear_unipotent.md) in the growing case as well.
* It remains to consider \(r\to\infty,\ r/n\to0\) and \(D\) nonprimary. Sections 5–6 give a separate matching argument at this scale. In particular the quadratic bound in the bounded-rank proof does not have to cover it.

All small-order terms below are uniform over fields unless a subsequence has already been fixed.

## 1. Two small centralizers and one element of large support

We need the following product fact in dimension \(N\). Given \(\eta>0\), there are \(\theta>0\) and \(N_0\) such that if two of three invertible matrices satisfy \(f\le\theta N\) and the third satisfies \(s\ge\eta N\), their three full linear classes multiply to contain 1 whenever their determinants multiply to 1 and \(N\ge N_0\). For three matrices of determinant one the result also holds on **any specified special linear classes**.

Here are details of the inputs and the passage between the two groups. With \(H={\rm GL}_N(q)\) or \(S={\rm SL}_N(q)\), we use the following results.

1. [Guralnick, Larsen and Tiep, *Character Levels and Character Bounds. II*, Theorem 1.3](https://arxiv.org/pdf/1904.08070#page=3) gives \(|\chi(u)|\le\chi(1)^\epsilon\) for arbitrary fixed \(\epsilon>0\) when the centralizer is at most \(|H|^\delta\) for sufficiently small \(\delta>0\). Both groups meet Definitions 1.1–1.2 there for large \(N\), since the perfect derived subgroup is \(S\) and its index is at most \(q-1\). Indeed the commuting matrix algebra has dimension at most \(Nf(u)\), by summing dimensions of homomorphisms between cyclic summands, bounding each by the dimension of the source. The orders of both groups are \(q^{N^2-O(1)}\). We may thus take \(\theta\) sufficiently small.
2. For \(v\in S\) of support at least \(\eta N\), [Larsen and Tiep, *Uniform Character Bounds for Finite Classical Groups*, Theorem 5.5](https://arxiv.org/pdf/2403.09046#page=25) gives \(|\chi(v)|/\chi(1)\le\chi(1)^{-\sigma\eta}\) on \(S\), for an absolute \(\sigma>0\).
3. For either group and each \(a>0\), the sum of \(\chi(1)^{-a}\) over nonlinear irreducible characters tends to zero. To see this, there are at most \(p(N)q^N\) full labels. For given invariant-factor degrees the monic quotients have degrees telescoping to \(m\), so there are at most \(q^m\) choices. A full label splits into at most \(q-1\) special classes. The partition bound \(p(N)\le e^{3\sqrt N}\) suffices. Therefore degrees above \(q^{KN}\), with \(Ka>3\), cause no problem. By [GLT, Theorems 1.1–1.2 and the definition of level](https://arxiv.org/pdf/1708.03844#page=3), lower degrees have bounded level depending on \(K\), and a nonlinear degree is at least \(q^{N-2}\) for large \(N\). The number at any fixed level \(j\) is at most \(q^{O_j(1)}\). Indeed up to a linear twist they occur in the permutation representation on ordered \(j\)-tuples of vectors. Its character norm squared counts the orbits on \(2j\)-tuples. For \(N>2j\) the kernel of the map taking the standard basis to the tuple determines this orbit, even in \(S\), by a determinant adjustment on a complement. There are at most \(q^{O_j(1)}\) subspaces of the fixed domain, and at most \(q-1\) twists.

For use on a block we must also handle a large-support matrix \(v\) of **arbitrary determinant** in the full group. Here is an extension of item 2. For a uniform \(h\in{\rm GL}_N(q)\), the probability that \(v^{-1}h^{-1}vh\) has support below \(\eta N/4\) is at most \(q^{-\eta N^2/3}\) for large \(N\). We can assume \(0<\eta\le1\). The dominant eigenvalue in that event is rational, and \(h^{-1}vh\) then differs from some \(\lambda v\) by rank at most \(\lfloor\eta N/4\rfloor\). There are at most \(q^{1+\eta N^2/2}\) such matrices, by factoring a low-rank map through that many coordinates, whereas the class size is at least \(q^{\eta N^2-O(1)}\) by the centralizer estimate.

Schur averaging gives
\[
 \frac{|\chi(v)|^2}{\chi(1)^2} =
 \mathbb E_h\,\frac{\chi(v^{-1}h^{-1}vh)}{\chi(1)} .
\]
For nonlinear \(\chi\) all constituents on \(S\) have degree at least \(\chi(1)/(q-1)\) by Clifford theory (also by the dimension of induction of any one constituent). None can be trivial, since otherwise \(\chi\) factors through the determinant. Apply item 2 to the commutators outside the exceptional event. Since \(q^{N-2}\le\chi(1)\le q^{N^2/2}\), the result after taking square roots is \(|\chi(v)|/\chi(1)\le\chi(1)^{-a_\eta}\) for some fixed \(a_\eta>0\) in both groups.

Now use the Frobenius class-product formula. Take \(\epsilon<a_\eta/3\) in item 1. The total absolute nonlinear contribution is at most \(\sum_{\chi(1)>1}\chi(1)^{-a_\eta+2\epsilon}=o(1)\). The linear contribution is 1 on \(S\) and \(q-1\) on the full group by the determinant condition. This proves the product fact.

## 2. Growth of the set of characteristic polynomials

For \(A,B\in{\rm GL}_N(q)\) let \(W(A,B)\) be the number of different characteristic polynomials of \(A zBz^{-1}\) as \(z\) runs over \({\rm GL}_N(q)\). For fixed \(\eta,\kappa>0\) there is \(\delta>0\) such that for sufficiently large \(N\),
\[
 s(A),s(B)\ge\eta N,\qquad m(A)\le(1-\kappa)N
 \quad\Longrightarrow\quad
 W(A,B)\ge q^{m(A)+\delta N}.                                             \tag{6}
\]
No determinant assumption is needed. This is the key strict gain over counting the possible inputs at one minimal degree. Passing to special linear relative conjugators may cost a factor \(q-1\) in a general set count if one chooses a favorable determinant coset. For the applications on actual classes below we instead give a construction on the specified coset.

We prove (6) by contradiction. Along a contrary sequence take limits of \(m(A)/N\to\alpha\) and of the fractions of dimension in invariant factors of each fixed degree \(i\), on each side. Let \(L_A,L_B\) be 1 minus the respective sums of the limiting fractions. These are nonnegative. Descending divisibility means all factors of a fixed degree on one side coincide. Set \(L=\max(L_A,L_B)\ge\alpha\). By a diagonal choice of cutoffs tending to infinity slowly, the factors above the cutoff have total dimensions \((L_A+o(1))N,(L_B+o(1))N\) and their numbers are \(o(N)\). Equivalently one can choose successively longer fixed initial ranges of degrees after the convergence on each has taken place. The support of a sum of any selection of invariant factors is the sum of their degrees minus their number, since they are still a divisibility chain.

**Case \(L=1\).** One matrix has \(f=o(N)\). By §1 the product attains every cyclic class of the required determinant, using that a cyclic output has \(f=1\). There are \(q^{N-1}\) polynomials. In the determinant-one case this holds for specified input classes as well by the special group version. The gap to \(\alpha\le1-\kappa\) is strict.

**Case \(0<L<1\).** Call the side with limit \(L\) the first side in this paragraph. Choose a sufficiently small fixed \(\xi>0\) with \(L+\xi<1\). We can select direct sums of invariant factors of **exactly the same dimension** \(M=(L+\xi+o(1))N\) on both sides, containing all factors above a fixed large cutoff \(K\). To see this take \(K\) so that the limiting masses above it are below \(L+\xi/4\) on both sides. Remove from each side the same total dimension \((1-L-\xi+o(1))N\) in parts at most \(K\). Group the parts of each degree into packets of dimension \(J={\rm lcm}(1,\ldots,K)\), losing at most \(KJ\) dimensions. Use the desired number of whole packets, rounded down equally. We can retain a positive proportion of every short degree of positive limiting mass, by choosing removals proportionally up to bounded rounding.

The first selected matrix has at most \((\xi+o(1))N\) invariant factors, since it includes the portion of mass \(L\) with \(o(N)\) factors. The second has support bounded below by a fixed positive fraction of \(N\) **independent of how small \(\xi\) is taken**. If \(L_B\) (or the corresponding limit on this side) is positive, the portion with \(o(N)\) factors suffices. If zero, the full support condition supplies a positive limiting mass in some fixed degree at least two. Include this degree in \(K\). The packets can be retained in a fraction at least \(L/2\) of that degree, since the retained fraction of the short mass tends to at least \(L\) on this side when its escaping mass is zero and the cutoff increases. More explicitly, with short mass \(w\) the retention fraction is \(1-(1-L-\xi)/w\), and here one can make \(w\) arbitrarily close to 1. Thus we can choose \(\xi\) small enough for §1, with its support parameter fixed in advance.

On the selected space attain all \(q^{M-1}\) cyclic output polynomials of the required determinant. On the complement use a fixed product. Multiplication by a fixed monic polynomial preserves distinctness. If the relative conjugator on the whole space must have a prescribed determinant, adjustments on a complement might change its product. One can partition the chosen block witnesses by their conjugator determinant and retain the largest part, of size at least \(q^{M-1}/(q-1)\). Use one fixed complementary conjugator correcting that common determinant, since the complement is nonempty. Fixed changes to the initial bases only change the determinant requested. The exponent still exceeds \(\alpha N\) by a positive fraction of \(N\).

**Case \(L=0\).** Here \(\alpha=0\). The support conditions imply that each side has a fixed degree at least two occurring linearly often. Take such degrees \(d,e\), and group copies into nonscalar blocks \(P,Q\) of common fixed size \(b={\rm lcm}(d,e)\). There are linearly many identical blocks on each side. Take \(k\) of these pairs, with \(k\) proportional to \(N\) and some complement left, and view them as restriction of scalars from \(E=\mathbb F_{q^k}\).

On the \(b\)-space align the two matrices so that \(u,Pu\) are independent and \(Qu=Pu\). This uses two vectors with independent first images in the respective spaces. Take a functional \(f\) with \(f(u)=0,\ f(Pu)=1\). For \(z\in E\), the trace of
\[
                P(I+zuf)Q(I-zuf)
\]
is a polynomial of degree two with leading coefficient \(-f(Pu)f(Qu)=-1\). There are at least \(q^k/2\) traces. Over the ground field each output polynomial is the product of the \(k\) Frobenius conjugates of its degree-\(b\) polynomial. A given such product has at most \(\binom{bk}{b}\) monic degree-\(b\) divisors over the algebraic closure by choosing roots with multiplicities. Hence there are at least \(q^k/(2\binom{bk}{b})\) distinct ground-field polynomials. The shears have determinant one and any fixed basis adjustment can use the complement.

In each case the lower limit of \(N^{-1}\log_q W(A,B)-m(A)/N\) along the chosen subsequence is positive, contradicting a sequence with gain tending to zero or less. This proves (6). For determinant-one inputs the same proof works with the relative conjugator required to have determinant one, reducing \(\delta\) if necessary. In case \(L=1\) use §1 on the actual classes, since a cyclic matrix can be chosen with determinant one for each such polynomial.

## 3. An injection for inputs near a scalar

Fix a lift \(g\) having at least \(u\) identical invariant factors \(P\) of degree \(d\). Suppose \(u\ge \epsilon n\) and \(d\) is bounded along our sequence. We will use this situation only with fixed positive \(\epsilon\). In the symmetric graph with edges \(XY\ni g\) up to conjugacy, use \(x^{-1}\) for a lift of the inverse of a source class. We claim that every source with \(s(x)\le\tau n\) can be assigned a distinct projective neighbor, for sufficiently small \(\tau>0\) depending only on \(\epsilon,d\).

Take \(x^{-1}=a(Z\oplus I)\) in suitable coordinates, with \(\dim Z=h_x\le2s(x)\), by omitting the singleton blocks at the unique dominant eigenvalue \(a\). There are such singletons, so the source does not split. On \(h_x\) copies of the transpose companion of \(P\) in \(g\), multiply on the **right** by \(Z\) on their first coordinates together and by the identity elsewhere. Also scale the entire output by \(a\). This is a product with the required inverse source because full conjugation preserves that special class. One may carry the construction back to the specified \(g\) by simultaneous conjugation. Reversing the order of the product does not change its special class, since both factors have determinant one.

Before scaling, the new part is presented over \(\mathbb F_q[t]\) by
\[
                     (P(t)-P(0)) I+P(0) Z .                              \tag{7}
\]
Indeed the unchanged shift rows of \(tI-y\) eliminate coordinates as in [the merger](linear_transport.md), using unit pivots. Equivalently its invariant factors are obtained by substituting \(z=1-P(t)/P(0)\) in those of \(zI-Z\), then making them monic. Polynomial equivalences to Smith form remain equivalences under substitution, and divisibility is preserved. A singleton of \(Z\) at 1 would give back \(P\). Consequently the change to the elementary-divisor multiset determines \(Z\) up to adding singleton 1-blocks. Indeed add back a common number of original copies of \(P\), then recover each monic polynomial by the injective substitution with known leading coefficient. The dimension \(n\) fixes the omitted singletons.

Here is the check for scalar identifications. Let \({\cal G}\) denote the multiset of elementary divisors of \(g\), and \(\Delta_i\) the signed change before scaling for each of two sources. If their outputs coincide projectively then
\[
          {\cal G}+\Delta_1=\lambda({\cal G}+\Delta_2)
\]
for \(\lambda\) the quotient of the dominant scalars times a central scalar. The action on monic polynomials is \(F(t)\mapsto\lambda^{\deg F}F(t/\lambda)\). For any irreducible \(p\) and any exponent \(j\ge1\), the number of elementary divisors at \(p\) of exponent at least \(j\) differs between \({\cal G}\) and \(\lambda{\cal G}\) by at most \(4d\tau n\). This follows by bounding the dimensions replaced on the two sides. These numbers are the last positions in the descending invariant-factor list where \(p^j\) still divides the factor, with trivial factors appended if needed. At a middle position of the run of \(u\) copies of \(P\), all divisibility tests are therefore unchanged, taking \(4d\tau<\epsilon/3\) and \(n\) large. Hence \(\lambda P=P\) and \(\lambda^d=1\).

It follows from (7) that both changes are fixed by \(\lambda\). Thus \({\cal G}-\lambda{\cal G}\) is also fixed by it. Summing around the finite scalar orbit gives zero, so this difference is zero in the free abelian group on elementary divisors. The determinant then gives \(\lambda^n=1\), and the two changes agree. Recovery from (7) proves that the source lifts are similar up to a central scalar. Their singletons guarantee the desired equality of actual projective classes. This proves the injection, including the identity source.

## 4. Targets with \(r\ge\eta n\)

Use the symmetric graph of [Reduction.lean](Reduction.lean), so an independent set \(I\) has no internal edges, including loops. Its members satisfy \(m(x)\le(1-\kappa)n\) for some fixed \(\kappa>0\), by §1 applied in the special group to \(x,x,g^{-1}\). Indeed \(f(x)\le n-m(x)+1\). For each \(m\) there are at most \(q^m p(n)(q-1)=q^{m+o(n)}\) actual projective inputs of that degree, by the quotient count. Any constructions with distinct output characteristic polynomials give at least the number of polynomials divided by \(q-1\) projective neighbors.

First pass to a subsequence with \(f(g)\ge\epsilon' n\), if available. Some *single* invariant factor \(P\) of bounded degree then occurs at least \(\epsilon n\) times. In fact at least half the factors have degree at most \(2/\epsilon'\), and equal degrees give equal factors. Fix \(\tau\) as in §3. With \(s(x)\ge\tau n\), (6) supplies \(q^{m(x)+\delta_1 n}\) neighbors for some \(\delta_1>0\), applying it to \(x^{-1},g\) and reducing the gain to absorb scaling. Choose \(0<\gamma<\min(\delta_1/3,\tau/3)\). Reserve by §3 only inputs satisfying **both** \(s(x)\le\tau n\) and \(m(x)\le\gamma n\). There are at most \(q^{\gamma n+o(n)}\) of them. The restriction on \(m\) is important for counting unused neighbors.

For any remaining member with \(m(x)\le\gamma n\) the gain \(\delta_1\) dominates the reservations. For \(m(x)>\gamma n\) we have \(s(x)\ge m(x)-1\ge\gamma n/2\), so (6) gives its own fixed positive gain \(\delta_2\) regardless of how it compares with \(\gamma\). Thus every remaining member has at least \(q^{m(x)+\delta_3 n}\) neighbors outside the reservations for some fixed \(\delta_3>0\). One of maximal \(m\) covers the cardinality of all the remaining members by the input count. The reserved members themselves already have distinct neighbors. This proves the independent-set test.

We may now suppose \(f(g)=o(n)\). Take nonempty deficient independent sets on a contrary sequence. If their maximum support is bounded below by a positive fraction of \(n\) after a subsequence, the corresponding member has \(q^{n-1}/(q-1)\) or more neighbors by §1 applied to \(g\) and cyclic output classes, with \(x^{-1}\) as the large-support element. This exceeds the total number of eligible inputs. Hence the maximum support \(s\) in these sets satisfies \(s=o(n)\). If \(s=0\) there is only the identity, which has a neighbor. Otherwise take a member attaining \(s\). The total number of classes of support at most \(s\) is at most
\[
                 (q-1)\sum_{i=0}^s p(i)q^i.                              \tag{8}
\]
Indeed record the dominant scalar and the similarity class of the normalized matrix on the image of its deviation. This determines the lift up to similarity by the shortening rule, and it has singletons.

Let \(m_g=m(g)\to\infty\). If \(m_g\ge4s\), put the entire nonsingleton part of \(x^{-1}/a\) into that cyclic block, padded by identities. This gives a nonscalar input there. The product with the cyclic block attains every cyclic polynomial of the required determinant having a **simple** root 1. This uses [Bünger–Nielsen, restated and proved in Nielsen, Theorem 1.2 and §2](https://arxiv.org/pdf/2606.17885#page=1) on the inverse cyclic block and the desired output, whose two coprime factors have degrees \(1,m_g-1\). There are \((q-1)q^{m_g-3}\) such polynomials for \(m_g\ge3\), by choosing the complementary polynomial with 1 excluded. The scalar \(a\) and the complementary product are fixed. The unsplit input permits arbitrary positioning against \(g\). Even after division by \(q-1\), this exceeds (8) for large \(n\), whether \(s\) stays bounded or grows.

If \(m_g<4s\), then \(s\to\infty\). Since \(f(g)=o(n)\), the mass in factors with degrees tending to infinity sufficiently slowly is \(n-o(n)\). More precisely choose \(K_n\to\infty\) with \(K_n f(g)=o(n)\), and take factors of degree \(>K_n\) until their total \(M\) first reaches \(2s\). We have \(2s\le M<6s\), and the selected matrix has \(f=o(M)\). Put the nonsingleton part of the normalized inverse input into this space, again padding by identities. Its support is \(s\), since the eigenspace at 1 has dimension \(M-s\ge s\) and other eigenspaces have dimension at most \(s\). By §1 all \(q^{M-1}\) cyclic polynomials of the required determinant occur. Again these beat (8), even after projection. This completes the large-support case.

## 5. A growing but sublinear target rank

Suppose \(r\to\infty,\ r=o(n)\) and \(g=cD\) as above, with \(D\) nonprimary. Work on the two full-label determinant slices with the integral weights and high-node relation of [linear_transport.md, §1](linear_transport.md). They apply because \(n>2r\), independently of (1) there. A low label has \(m<2r\). We first establish enough choices for such labels, and then bound the incoming mass at any one label.

For a low label take the shortest initial list of invariant factors whose dimension \(M\) reaches \(5r\). Thus \(5r\le M<7r\). Call the selected sum \(A\), with the rest \(T\). Change only this prefix, using \(D_0\) or \(D_0^{-1}\) padded by identities to dimension \(M\). This multiplier has support \(r\ge M/7\). The degree \(m(A)=m\le 2M/5\). If \(s(A)<r/2\) the prefix has a linear invariant factor, since otherwise its support would be at least \(M/2\). Then the entire remaining tail consists of the same linear factor and \(s(x)=s(A)\).

Apply (6) first for prefix support at least \(r/2\), obtaining \(q^{m+\delta_1 r}\) full output labels for a fixed \(\delta_1>0\). All choices are legitimate in either direction, because only full conjugacy matters for the weighted edges and the multiplier has singletons. Choose \(0<\gamma<\min(1/4,\delta_1/3)\). On both sides reserve inputs with \(s(x)\le r/2\) and \(m\le\gamma r\) by the disjoint singleton change of [§2 of the transport proof](linear_transport.md#2-the-first-low-labels). There are ample singletons since \(r=o(n)\). The new support is \(s(x)+r>r/2\), the dominant scalar is recoverable, and the weights are one. The new minimal polynomial has degree at most \(m+r\), because the old polynomial already contains the dominant linear factor and adjoining the new part can add at most \(r\) to the degree of the least common multiple. Thus both sides of each reserved edge are low. These assignments are disjoint, with no need for \(D\) to be real.

There are at most \(q^{\gamma r+o(r)}\) reservations on each side. Indeed only the dominant scalar and at most \(r/2\) degrees of shortened data are needed, and the minimal degree of the normalized restriction is at most \(\gamma r\). Count each possible restriction by the quotient estimate. If an unreserved low label has \(m\le\gamma r\), its prefix has support at least \(r/2\) and the first gain applies. Otherwise its prefix has support at least \(m-1\ge\gamma r/2\), giving a fixed gain \(\delta_2>0\) from (6).

Discard all reserved destinations. Also discard all outputs of minimal degree at most \(m\). Indeed such a changed prefix has minimal degree at most \(m\), giving at most \(p(M)q^m\) possible labels. For a fixed input the complementary factor is fixed, so this counts all discards of this kind. For some fixed \(\delta>0\) each remaining low label has at least
\[
               q^{m+\delta r}                                              \tag{9}
\]
choices, each of strictly larger minimal degree and of degree at most \(M+m<9r\).

### Incoming mass

Fix a proposed destination \(y\) with \(m(y)<9r\). It has at most \(q^{o(r)}\) possible decompositions at the label level as a changed prefix of dimension at most \(7r\) and a complementary multiset \(T\). Here the dimension \(n\) can be arbitrarily large compared with \(r\). To prove the bound let \(k\) be the number of different prime polynomials of \(y\). We have \(k\le9r\), and \(k=o(r)\) over bounded fields, since the sum of their degrees is at most \(9r\) and only boundedly many can have bounded degree. For each prime record the partition of exponents taken in the changed prefix. These \(k\) partitions have total weight at most \(7r\) even if prime degrees are ignored. Their number is bounded for every \(t>0\) by
\[
 \exp(7rt)\prod_{j\ge1}(1-e^{-tj})^{-k}\le\exp(7rt+2k/t).
\]
Take \(t=\sqrt{k/r}\) if \(k>0\). The logarithm is \(O(\sqrt{rk})\), which is \(o(r\log q)\) over bounded fields and also along \(q\to\infty\). This proves the uniform claim. Complementary elementary divisors are uniquely determined by subtraction.

For each decomposition and each fixed source degree \(m\), the possible old prefixes number at most \(p(M)q^m\), regardless of whether all could coexist with \(T\) in the required order. Hence the number of possible source labels of that degree is at most \(q^{m+o(r)}\). Each source weight is at most \(m\). Send its remaining mass uniformly over the choices in (9). Even if every candidate source sends its original weight in this manner, the total arriving at a given destination is at most
\[
                    \sum_{m<2r} m q^{m+o(r)}q^{-m-\delta r}
                      \ \le\ q^{-\delta r/2}                               \tag{10}
\]
for large \(r\). Process both lists in increasing minimal degree. At a low vertex first subtract what has already been used from the opposite list, then send the remainder. Every chosen destination lies later in this order or is high. Its capacity is at least one before these transfers, so (10) guarantees feasibility. No high label loses more than (10), and only those of minimal degree below \(9r\) can lose anything.

## 6. Finishing the high tree after the small transfers

Use the internal high-node edges from §1 of the transport proof and process upward. For a high child of tail \((A,R)\) and top degree \(l\ge2r\) it is enough to offer parent labels of top \(A Q\) with \(Q\) irreducible of degree \(l\), \(Q\ne A\), of the required determinant. There are at least \(q^{l-1}/l-1\) of them. At the parent they are disjoint for different children if \(l>\deg A\) by the unique large prime. When \(l=\deg A\) at most two children can share any top. They do not overlap the unequal-degree case.

For a given child subtree, any exceptional high leaf either is the child itself or has a prefix of total size \(l\) before \((A,R)\) with repeated largest degree. Its one-sided mass is accounted for by the bound \(l+l p(l)q^{l/2}\) for all such leaves. Other high nodes have balanced original margins. The total loss caused by (10) on either side in the subtree is at most
\[
                 q^{-\delta r/2} p(l) q^{\min(l,9r)} .
\]
This follows by the prefix degree count, with no extra label weight needed because (10) bounds absolute mass. The sum of the two bounds is \(o(q^{l-1}/l)\) uniformly for \(l\ge2r\). For \(l\le18r\) the factor \(q^{-\delta r/2}\) absorbs \(p(l)\) and every polynomial factor. For \(l>18r\) use \(9r<l/2\). Each candidate initially has at least \(1-q^{-\delta r/2}\) free units, so even dividing that capacity by two suffices.

As in the bounded-rank proof, the actual upward request equals the absolute imbalance after the preliminary transfers in the entire high subtree. It is bounded by the counts just given. At the root equality of the original totals and conservation of matched mass leave zero imbalance. Projecting and averaging the transport proves the required inequality. This contradicts the last possible sequence of failures and completes the paper argument.

**Verification boundary.** The proof invokes the indicated character and cyclic-product theorems, the earlier weighted-label calculation and the cited earlier low-rank cases. Its use of limits is non-effective. The companion constructions, counting inequalities and selected algebraic identities have separate checks. No complete formalization of this theorem or of the universal conjecture is claimed.
