# Varying both primes in bounded Lie rank

For each absolute root system, as the field size tends to infinity, the probability that independent uniform Sylow subgroups of two prescribed prime divisors generate the finite simple group tends to one, **uniformly over both primes away from the defining characteristic**. The argument allows a repeated prime. For the existence assertion with the defining prime one can use [Burness–Guralnick, Remark 1(b)](https://arxiv.org/pdf/2204.04311).

This is a finiteness result. It does not give a usable last field size to check. It uses [Burness–Gerhardt–Guralnick, Corollary 11 in the linked version](https://arxiv.org/pdf/2108.06592) for *fixed* primes, and [Larsen–Pink, Theorems 0.6 and 3.4](https://people.math.ethz.ch/~pink/ftp/LP5.pdf) for a uniform representation and group orders. The conjugator argument below is intended to make the change in quantifier explicit.

## 1. Notation and estimates

Let \(X\) be the connected simple **adjoint** algebraic group of the fixed type over \(\overline{\mathbb F}_p\), of dimension \(d\). Write
\[
 S_F=(X^F)',\qquad Q=Q_F
\]
for a Frobenius map \(F\), with the size parameter of Larsen–Pink §3. Thus \(Q\) is the usual field size except that for Suzuki and Ree it is the square root of the usual field size. For large \(Q\), \(S_F\) is the finite simple group and \(|S_F|\asymp |X^F|\asymp Q^d\). All implicit constants below depend only on the root system. We can work in a fixed closed matrix embedding of the split adjoint group scheme, adjoining a determinant inverse coordinate as needed. In particular dimension, ambient matrix size and degrees of group operations are bounded across characteristics.

We use the standard description of Frobenius maps by the classification of isogenies, as in [Larsen–Pink §3](https://people.math.ethz.ch/~pink/ftp/LP5.pdf). Up to inner conjugacy there is a field power followed by a diagram automorphism. For \(B_2,F_4\) in characteristic 2 and \(G_2\) in characteristic 3 we also have the basic exceptional endomorphism whose square is the prime field Frobenius. In those cases take powers of that endomorphism, using even powers for ordinary field maps. An inner factor can be absorbed by conjugacy by Lang–Steinberg. In particular there are boundedly many standard choices for a given parameter, and coordinate degrees are \(O(Q)\), also after inner conjugation.

For the classification of isogenies use [Geck–Malle, §§1.2–1.4 and Examples 1.4.20–21](https://arxiv.org/pdf/1608.01156) in addition to Larsen–Pink. After conjugating the image of a Borel and a torus back to the given pair, an isogeny induces a permutation of simple roots with root scalings by powers of \(p\). The Cartan pairing gives equal scalings across a simple edge and across a multiple edge unless its two lengths are interchanged. A length interchange requires the edge multiplicity to be \(p\), with scales differing by that factor. The only irreducible diagrams admitting the interchange are \(B_2,F_4,G_2\), with \(p=2,2,3\), respectively. The normalized maps are the indicated field and diagram maps or the basic exceptional map followed by field powers. Uniqueness up to inner factors comes from the isogeny theorem. This also justifies using half exponents in the comparison of \(F D^{-m}\) with the identity. The argument remains asymptotic and supplies no explicit last field size.

Here are the elementary point estimates we need. If a closed variety \(Y\) in one or a bounded number of copies of \(X\) has dimension \(b\) and degree \(D\) (sum over components), then
\[
 |Y\cap (X^F)^l|\le C D Q^b.                                      \tag{1}
\]
There is no stability assumption on \(Y\). Intersect with the equations \(F(x_i)=x_i\), whose common zero set is finite. On each positive-dimensional component use a linear combination not vanishing identically on any such component, possible over the infinite algebraic closure. Retain zero-dimensional components. Affine Bézout and at most \(b\) dimension drops prove (1). In particular a polynomial nonzero on \(X\) of degree \(L\) has at most \(O(L Q^{d-1})\) zeros on \(X^F\) for \(L\ge1\).

For a tuple \(A\) of elements of \(X\) of bounded length, its simultaneous centralizer and the closure of its algebraic conjugacy orbit have bounded degree, uniformly in the entries. The former is cut out by bounded-degree equations. For the latter take the graph of the conjugation map on \(X\) and project, using the degree bound under linear projection. Both facts also follow by affine Bézout. The orbit dimension is \(d-\dim C_X(A)\), using dimensions of varieties, without any separability assumption. For a subgroup one can keep a tuple from it spanning its matrices in the fixed faithful embedding, of length at most the square of the matrix size. This gives the exact same algebraic centralizer.

## 2. Two fixed Sylows work over arbitrarily large extensions

Fix **one** \(F\) with \(Q\) large, primes \(r,s\ne p\) dividing \(|S_F|\), and Sylows \(P,R\) of those primes in \(S_F\). There exist arbitrarily large \(j\) such that
\[
 S_F\le S_{F^j},\qquad P\in\operatorname{Syl}_r(S_{F^j}),\qquad
 R\in\operatorname{Syl}_s(S_{F^j}).
\]
The inclusion follows by taking commutators of the fixed groups. To see the orders, require \(j\equiv1\) modulo the diagram order, or \(j\) odd for Suzuki and Ree. The ordinary integer field parameter \(u\) then changes to \(u^j\) in the same order formula. The standard simple-group orders are integer polynomials in \(u\) divided by the center factor. For split and twisted types the possible nonconstant divisors are gcds with \(u\pm1\) or \(u^m\pm1\), with a bounded first argument for fixed rank. For Suzuki and Ree the formulas are polynomial in \(u=Q^2\). Equivalently these facts follow from the finite reductive order formula and the action on the finite center of the simply connected cover. The center factor is prime to \(p\) and depends on \(u\) modulo the prime-to-\(p\) part of a fixed integer. Keep that residue fixed. For each \(\ell=r,s\), keep the numerator unchanged modulo \(\ell^{v_\ell(\mathrm{numerator})+1}\). All required congruences follow by taking \(j-1\) a multiple of finitely many multiplicative orders, since the moduli are coprime to \(u\). No uniform bound on \(j\) is needed.

Now apply the fixed-prime theorem of Burness–Gerhardt–Guralnick along these extensions. By conjugacy, for arbitrarily large \(j\) there exists \(g_j\in S_{F^j}\) with
\[
 \langle P,g_j R g_j^{-1}\rangle=S_{F^j}.                         \tag{2}
\]
These primes may have depended on \(F\). The estimates that follow will be independent of them and of the first successful \(j\).

Put \(c_P=\dim C_X(P)\), \(a_P=d-c_P\), and likewise for \(R\). An important strict inequality is
\[
 a_P+a_R\ge d+1.                                                  \tag{3}
\]
Indeed the algebraic centralizer of \(S_{F^j}\) is trivial for large \(j\). If a nonidentity element centralized it, its proper centralizer of bounded degree would contain \(\gg Q^{jd}\) points of \(X^{F^j}\), contradicting (1). Here adjointness removes the center. It follows that the double coset \(C_X(P)g_j C_X(R)\) has dimension \(c_P+c_R\). If this were \(d\), each such double coset would contain a nonempty open subset of the irreducible variety \(X\), by constructibility. They would all be the same double coset. But then all the groups in (2) would be conjugate in \(X\), contrary to their unbounded orders. Thus \(c_P+c_R<d\), proving (3).

## 3. A single bounded-degree condition on the conjugator

Take the representation \(\rho:X\to\mathrm{GL}_N\) over the integers from Larsen–Pink Theorem 0.6. For a finite subgroup \(H\), the equality
\[
 \operatorname{span}\rho(H)=\operatorname{span}\rho(X)
\]
implies every \(H\)-invariant subspace is \(X\)-invariant. Therefore \(S_D\le H\le X^D\) for some Frobenius map \(D\). Both inclusions matter because a group between these two need not be perfect.

The span equality holds for the groups in (2) for large \(j\). Otherwise some linear functional on matrices would vanish on \(\rho(S_{F^j})\) but not on \(\rho(X)\), contradicting (1) for the bounded-degree composite with \(\rho\). Write \(b=\dim\operatorname{span}\rho(X)\le N^2\). Words of length at most \(N^2\) in the letters \(P\cup g_j R g_j^{-1}\), including the empty word, span this space. Indeed once the increasing sequence of spans stops growing it is stable under right multiplication by all generators. Choose \(b\) such words with a nonzero \(b\)-rowed minor of their flattened matrices. Replace \(g_j\) by the variable \(g\). This minor is a regular function on \(X\) of uniformly bounded degree, nonzero at \(g_j\).

We can also enforce \(|\langle P,gRg^{-1}\rangle|>B\) for any fixed constant \(B\). At a sufficiently large extension choose \(B+1\) distinct word values of length at most \(B\), using the same stabilization argument for word balls. For each pair take one differing matrix entry in the faithful embedding and multiply the corresponding differences into the minor. The product is still nonzero with degree bounded in terms of the type and \(B\). By (1), all but an \(O_B(1/Q)\) fraction of \(g\in S_F\) satisfy both conditions. This handles arbitrarily many letters in \(P,R\) without introducing a parameter space of growing dimension.

## 4. Frobenius maps for the residual subgroups

We record the needed nesting argument to include graph twists and exceptional twists. Suppose \(S_D\le X^F\) and put \(T=Q_D\). For sufficiently large \(T\),
\[
 F=D^m \quad\text{for an integer }m\ge1.                           \tag{4}
\]
Conjugate both maps to make \(D\) standard. On algebraic-closure points take \(m\) a nearest nonnegative integer to \(\log Q/\log T\). The bijection \(F D^{-m}\) fixes \(S_D\) pointwise. Either it or its inverse is an algebraic map of degree \(O(\sqrt T)\). Indeed in the ordinary case the field exponents subtract, and the remaining absolute exponent is at most half the exponent for \(D\). Diagram and inner automorphisms have bounded degree. In the special characteristics and types above, use the integer powers of the basic exceptional map instead, with the same argument in half field exponents. Inner factors move past field powers on points by applying the field power to the conjugating element. Thus the indicated degree estimate holds even for a negative difference by taking the inverse. If the resulting map were not the identity, one of its coordinate differences from the identity would vanish on \(S_D\) but have only \(O(\sqrt T\,T^{d-1})\) zeros on \(X^D\) by (1). This contradicts \(|S_D|\gg T^d\). Hence \(F=D^m\) on points, which suffices. The value \(m=0\) is impossible for a Frobenius map.

Choose \(B\) in §3 so large that \(|X^D|>B\) forces \(T\) above this threshold. For a proper generated subgroup of \(S_F\) passing the test in §3, (4) holds with \(m\ge2\), since \(m=1\) forces it to contain \(S_F\). Consequently \(T=Q^{1/m}\le\sqrt Q\), and there are \(O(\log Q)\) possible \(m\). For each \(m\) there are boundedly many inner-conjugacy types of maps \(D\). Two inner-conjugate choices with \(D^m=F\) are conjugate by an element of \(X^F\), since their conjugator commutes with \(F\) as an inner automorphism, \(F\) is surjective and \(X\) is adjoint. The number of possible groups \(X^D\) for one type is thus at most
\[
 |X^F|/|X^D|\ll (Q/T)^d.                                        \tag{5}
\]

## 5. Counting the two simultaneous containments

Take independent uniform \(u,v\in S_F\). Relative conjugation \(u^{-1}v\) is uniform, so §3 applies unchanged to the generated subgroup up to conjugacy. For a fixed \(X^D\) in (5) take the bounded tuple \(A\) from \(P\) in §1. Its \(S_F\)-orbit has size \(\gg Q^{a_P}\) by (1) on its centralizer. At most \(O(T^{a_P})\) tuples of that orbit lie in \((X^D)^{|A|}\), by (1) applied to the algebraic orbit closure. Thus
\[
 \Pr(uPu^{-1}\le X^D)\ll (T/Q)^{a_P}.
\]
Using independence, (3) and (5), the probability that some group for a given \(m\) contains both conjugates is
\[
 \ll (T/Q)^{a_P+a_R-d}\le Q^{-1/2}.
\]
Summing over \(m\) and adding the excluded proportion from §3 gives failure probability \(O((1+\log Q)/\sqrt Q)\), uniformly in the two primes. This proves the claimed bounded-rank assertion by taking a maximum over the finitely many root systems of any bounded rank.

The degree and size constants in the proof are not evaluated. In particular (2) over large extensions alone would give no descent to a particular small field. The bound above is the reason one can return to the original field only once its size is sufficiently large.
