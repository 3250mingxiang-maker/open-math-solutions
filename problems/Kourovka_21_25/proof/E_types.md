# The four exceptional families of type E

All four estimates are uniform from \(q=2\) onwards. [The structural appendix](reductive.md) gives the rational-torus, centralizer, Bruhat and flag arguments. The maximal subgroup inputs are identified in §5.

## 1. Reduction and notation

Take \(X\) simply connected of type \(E_n\), \(n=6,7,8\), with Frobenius \(F\) over \(\mathbb F_q\). Put \(D=X^F\), \(G=D/Z(D)\) and \(x=q\) except in type \({}^2E_6\) where \(x=-q\). By the earlier results on 2 and the defining characteristic consider only an odd prime \(r\nmid q\) dividing \(|G|\). If \(P\) is a Sylow in \(D\) its image is a Sylow in \(G\). The preimage of that image is \(PZ(D)\) with unique Sylow \(P\). Thus the normalizer quotient in \(G\) is at most
\[
 Y=|N_D(P)|/|P|.
\]
All parabolic indices and actions used here are unchanged by the center.

For a maximal subgroup \(M<G\) and uniform conjugate of the projected Sylow let \(f_M(P)\) be the probability of containment in \(M\). By the Sylow count in [the large-rank note](large_rank.md), the diagonal contribution satisfies
\[
 [G:M]f_M(P)^2\le Y^2/[G:M].
\]
It is also exactly the square of the number of fixed cosets divided by the index, by counting conjugators. We use the latter for parabolics of ranks 6 and 7. If the sum over maximal classes is less than one for each prime, Cauchy–Schwarz implies the same for every mixed pair. The union bound then proves existence.

## 2. A toral subgroup and its roots

Write \(d=\operatorname{ord}_r(x)\), \(a=\#\{i\in I_n:d\mid i\}\), using the degrees
\[
 I_6=(2,5,6,8,9,12),\quad I_7=(2,6,8,10,12,14,18),\quad
 I_8=(2,8,12,14,18,20,24,30).
\]
The prime-to-characteristic factors of \(|D|\) are \(|x^i-1|\). With \(v=v_r(\Phi_d(x))\), lifting the exponent gives
\[
 |P|=r^{av}u,\qquad u=\prod_{d\mid i,\ i\in I_n}(i/d)_r.
\]
Here \(z_r\) means the \(r\)-part. We have \(r\nmid d\) and \(v=v_r(x^d-1)\).

For every \(n,d\), `e_roots.py` specifies a word for \(w\in W(E_n)\) with \(w^d=1\) and characteristic polynomial having precisely \(a\) copies of \(\Phi_d\). Use a rational torus \(T\) with Frobenius on cocharacters \(xw\). This is possible by rational torus parametrization. For the twisted case the nontrivial diagram automorphism equals \(-1\) times a Weyl element, so the coset is \(-W\). Explicitly the word `024135` repeated six times acts by minus the diagram symmetry in our numbering.

The order of \(T^F\) is \(|\det(xw-1)|\). Since \(r\nmid d\), only \(\Phi_d(x)\) contributes to the \(r\)-part. Thus \(B=(T^F)_r\) has order \(r^{av}\), and its subgroup \(A=B[r]\) corresponds in the cocharacter lattice modulo \(r\) to the image of
\[
 J(x)=1+xw+\cdots+(xw)^{d-1}.
\]
Indeed \(J(x)/d\) is the projector onto the fixed space modulo \(r\). Let \(L=C_X(A)^\circ\). Its roots \(\Delta\) relative to \(T\) are exactly the roots trivial on \(A\). One way to see this is that the torus and the root groups of all such roots centralize \(A\), and they account for the entire fixed tangent space by the root decomposition. The subsystem is closed under negation and under root sums that are roots, giving the connected reductive subgroup of that dimension.

Here and below the simple coroots form a basis because \(X\) is simply connected. The types are simply laced, so use the same coordinate vectors for the roots and coroots with Gram matrix \(C\) equal to the Cartan matrix. For each root \(\beta\), the row \(\beta^t C J(z)\) is reduced modulo \(\Phi_d(z)\). If the row is zero, \(\beta\) belongs to \(\Delta\). Otherwise the script sequentially takes extended gcds of \(\Phi_d\) with the entries over the rationals, checking the polynomial identities and that the final gcd is one. No denominator has an odd prime divisor congruent to 1 modulo \(d\). Reduction modulo \(r\) therefore rules out a zero row at \(z=x\). This proves that \(\Delta\) consists exactly of the roots perpendicular to the rational \(\Phi_d\)-space of \(w\). The rational description follows by evaluating at each complex primitive \(d\)-th root, using the same projector. In particular the roots in the real span of \(\Delta\) are precisely \(\Delta\).

The only nonempty cases in the 39 rows are as follows. With at most six roots in these simply laced subsystems, their ranks and cardinalities determine the listed types.

| \(n\) | \(d\) | \(\Delta\) |
|---:|---|---|
| 6 | 5 | \(A_1\) |
| 7 | 4, 8, 12 | \(A_1^3\) |
| 7 | 5, 10 | \(A_2\) |
| 8 | 7, 14 | \(A_1\) |
| 8 | 9, 18 | \(A_2\) |

## 3. Why we can use \(A\) to bound the normalizer

Choose \(P\) containing \(B\). When \(u=1\) there is nothing to show since \(B=P\). The degree lists give exactly three other situations. In each we choose \(P\) so \(B\) is characteristic, hence \(N_D(P)\) normalizes \(A\). No split extension of the torus by its Weyl group is required. The finite algebraic-torus normalizer has quotient \(C_W(w)\) over \(T^F\), by Lang's theorem for the connected torus.

**Scalar \(w\).** This covers \(d=1\) and also \(d=2\) for \(n=7,8\). In these cases \(w=I\) or \(-I\) respectively and \(u=|W|_r\), with \(|W|=\prod I_n\). Take \(P\) in the torus normalizer. We have \(B\cong(C_{r^v})^n\). Let \(B'\) be an abelian normal subgroup of \(P\) of order \(|B|\). For each Weyl image \(g\) of a member of \(B'\), commutators with \(B\) lie in \(B\cap B'\) and commute with that member. Thus \((g-1)^2=0\) on \(B[r]\).

In the integral root lattice \((g-1)^tC(g-1)=C(2-g-g^{-1})\), so \(\|g\beta-\beta\|^2\) is divisible by \(r\) for every root. For a moved root the possible squared distances are \(2,4,6,8\). Hence a nonidentity \(g\) can occur only for \(r=3\), with distance squared six for every moved root. Then \(g^3=I\bmod 3\), so in fact \(g^3=I\), since two distinct roots congruent modulo three would have squared distance at least 18. Each moved root satisfies \(\beta+g\beta+g^2\beta=0\) by the inner products. Thus the moved roots are perpendicular to the fixed space. Irreducibility of the root system excludes a nonempty set of fixed roots orthogonal to all moved roots. All roots must be moved and \(g\) has zero fixed space over the rationals.

Consequently every nonidentity member of the abelian image of \(B'\) has order three and no eigenvalue 1. Simultaneously diagonalizing over \(\mathbb C\), each character must be faithful, so the image has order at most three. For a nontrivial image, \(|\det(g-1)|=3^{n/2}\), and the kernel on \(B\) has at most that size by Smith normal form. But \(B'\cap B\) would have size \(3^{nv-1}>3^{n/2}\). This contradiction proves uniqueness among abelian normal subgroups of the given order and hence characteristicity.

**\(n=6,d=2,r=3\).** Here \(u=9\), \(B\cong(C_{3^v})^4\) by the two idempotents for the involution \(w\) over the 3-adic integers. The function `folded` constructs commuting order-three elements with image \(U\) of size 9 in \(C_W(w)\). Thus \(P\) can be taken in the torus normalizer with image \(U\). On \(A\) all eight nonidentity elements have 9 fixed vectors, and \(U\) has 3 in common. These assertions are checked by enumeration in the six-dimensional lattice modulo 3. A subgroup of \(U\) of rank \(j=1,2\) fixes at most \(3^{(3-j)v}\) elements in \(B\), by its successive layers. An abelian subgroup of order \(3^{4v}\) with this image would intersect \(B\) in \(3^{4v-j}\) elements, too many. Again \(B\) is characteristic.

**\(n=8,d=4,r=5\).** Here \(u=5\), so \(B\) has index 5 in \(P\) and is normal. Since \(\Delta\) is empty, \(L=T\), so \(P\) already normalizes \(T\). Its order-five Weyl image commutes with \(w\), and the code verifies \(w^2=-I\). A generator \(g\) of the image is therefore linear on a four-dimensional space over \(\mathbb Q(i)\). The fifth cyclotomic polynomial is irreducible there, since the unique quadratic subfield of the fifth cyclotomic field is real. Hence \(g\) has characteristic polynomial \(\Phi_5^2\) over \(\mathbb Q\). It fixes at most \(|\det(g-1)|=25\) elements of the torus by the lattice determinant formula. An abelian subgroup of order \(5^{4v}\) different from \(B\) would have \(5^{4v-1}\) elements in \(B\) fixed by \(g\), impossible.

## 4. Normalizer computation

An element of \(N_D(A)\) normalizes \(L\). Adjust it on the left by an element of \(L\) over the algebraic closure to normalize \(T\), using conjugacy of maximal tori of \(L\). Its Weyl image preserves \(\Delta\) and is determined modulo \(W_\Delta\). This gives an injection of \(N_D(A)/L^F\) into \(N_W(\Delta)/W_\Delta\), since a representative with Weyl image in \(W_\Delta\) lies in \(L\). Rationality before adjustment means that the Weyl image commutes with \(w\) modulo \(W_\Delta\), since the adjusted element and its Frobenius image differ by a member of \(L\).

Put \(V=(\operatorname{span}\Delta)^\perp\). The induced action on \(V\) is faithful on this quotient. Indeed the pointwise stabilizer in a Weyl group of a real subspace is generated by the root reflections whose hyperplanes contain it. This follows by taking a generic vector of the subspace, moving it to the closed fundamental chamber, and using its wall reflections. By §2 these are exactly the reflections for \(\Delta\). On \(V\) the action commutes with \(w\) and preserves the finite set of orthogonally projected roots.

The routine `centralizer` bounds the order of this last permutation group by \(c\) using stabilizers. The projected roots span \(V\). Initially a vector \(v_0\) has possible images with identical \((\langle w^j v_0,v_0\rangle)_{0\le j<d}\). Choose any vector with more than one possible image and multiply the running upper bound by its number of candidates. In its stabilizer, discard for every vector all images inconsistent with its inner products with the powers of the newly fixed vector. Iterate to singleton rows. At each step orbit-stabilizer justifies the multiplier, including when the candidate sets overcount the true orbits. For scalar \(w\) use \(|W|\) directly. The code scales the projections to integral vectors. The largest permitted scale is 64. The matrices are products of root reflections with root columns, so the integer dot products are far within signed 64-bit range. For instance each coordinate of a projected root before scaling is at most \(\sqrt{2(C^{-1})_{ii}}\) by Cauchy–Schwarz.

Let \(l=\operatorname{rank}\Delta,\ h=|\Delta|\), \(b_n=2\) for \(\Delta=A_2\) and 1 otherwise. The connected center of \(L\) has cocharacter space \(V\), containing the entire rational \(\Phi_d\)-space. Its fixed-point order is at most \(|\Phi_d(x)|^a(q+1)^{n-l-a\varphi(d)}\). The semisimple part costs at most \(b_n q^{l+h}\). In type \(A_1^j\) allow permutations of the factors, giving orders built from \(\mathrm{SL}_2(q^t)\) for cycle lengths \(t\). In type \(A_2\) use the larger unitary order. These order computations are unaffected by central isogeny of connected groups over the field, as also follows from the finite reductive order formula. We get
\[
 Y\le \frac{c\, b_n\, |\Phi_d(x)|^a(q+1)^{n-l-a\varphi(d)}q^{l+h}}{r^a u}.
\]
For \(n=6,d=2\) use the actual torus order \((x+1)^4(x-1)^2\le(q+1)^2 q^4\) in the numerator after the factor \(c\).

`e_check.py` bounds \(|\Phi_d(x)|/q^{\varphi(d)}\) by summing absolute coefficients in descending order with weights \(1,1/2,1/4,\ldots\). It checks each prime giving \(u>1\), and for the rest the smallest possible odd prime \(1\bmod d\) outside that list. Dividing through by the indicated power of \(q\) leaves nonpositive exponents, bounded at 2. The resulting bounds are
\[
 Y\le\begin{cases}
 27q^6& n=6,\ d\ne5,\\
 3q^8& n=6,\ d=5,\\
 18q^{13}&n=7,\\
 200q^{14}&n=8 .
 \end{cases}
\]
The actual rounded-up constants used for ranks 7 and 8 leave slack, with computed maximum coefficients 6 and 175 respectively.

## 5. Maximal subgroup estimates

### Parabolics in ranks 6 and 7

For a rational parabolic type \(J\), let \(m_J=|W:W_J|\) and \(b_J=\dim X/P_J\). There are at least \(q^{b_J}\) rational flags of this type by the open Bruhat cell. The simply connected finite group acts transitively by Lang's theorem. The number fixed by \(P\) is at most
\[
 m_J(q+1)^{h/2}.
\]
Here is the justification. It suffices to count parabolics containing \(A\). Any such parabolic admits a Levi containing \(A\), since a prime-to-characteristic finite subgroup is conjugate into a Levi by the unipotent radical. For this last fact one can take a finite field extension over which the parabolic, a Levi and \(A\) are defined, then use Schur–Zassenhaus over the image of \(A\) in the Levi quotient. The connected center of the chosen Levi is in \(L\). A maximal torus of \(L\) containing this center is a maximal torus of \(X\) lying in that Levi, because the Levi is the centralizer of its connected center. By \(L\)-conjugation the parabolic can therefore be moved to one containing \(T\). There are \(m_J\) of those. Each \(L\)-orbit is a partial flag variety of \(L\), since the intersection with \(L\) of a parabolic containing \(T\) is parabolic in \(L\), by the defining cocharacter.

Only Frobenius-stable orbits contribute. On any such orbit with a rational point the count is at most the full rational flag count for \(L\), by the rational parabolic description and projection of flags. For \(A_1^j\) the bound is \(\prod_t(q^t+1)\le(q+1)^j\) over the factor cycles. For \(A_2\) it is at most \((q+1)(q^2+q+1)\le(q+1)^3\), including the twisted count \(q^3+1\). For empty \(\Delta\) each orbit is a point. This proves the bound.

The following pairs \((m_J,b_J)\) come directly from deleting one node, or a diagram orbit in twisted type, using the Weyl orders and numbers of positive roots. Repetitions indicate multiplicity.

| Type | Pairs |
|---|---|
| \(E_6\) | \((27,16)\) twice, \((72,21)\), \((216,25)\) twice, \((720,29)\) |
| \({}^2E_6\) | \((72,21),(270,24),(720,29),(2160,31)\) |
| \(E_7\) | \((56,27),(126,33),(576,42),(756,42),(2016,47),(4032,50),(10080,53)\) |

The function `parabolic_rows` independently constructs the two integers in each row. For the first it enumerates the Weyl orbit of the sum of the fundamental weights at the deleted nodes. Its stabilizer is precisely \(W_J\) by the fundamental chamber description. For the second it counts positive roots with some nonzero coefficient at a deleted node. Thus the parabolic diagonal sum is at most \(\sum_J m_J^2(q+1)^h/q^{b_J}\).

### Remaining classes in rank 6

Use [Craven, Tables 2, 3, 9 and 10](https://arxiv.org/pdf/2103.04869). We only need the simple group. The sum of nonparabolic orders over classes is at most
\[
 3q^{52}+8q^{46}+(2000+20q)q^{39}.
\]
The first term covers the at most three \(F_4\) classes. The second allows the minus ten-dimensional orthogonal normalizer in twisted type, with its torus. For the last term the ordinary and twisted subfield rows cost at most \(20q\cdot q^{39}\) by the degree at least two, allowing up to three classes and an outer factor of three in each row. For clarity, the following bounds explain the fixed allowance of 2000 in units of \(q^{39}\).

* In the two tables the \(A_1A_5\) row costs at most \(8q^{38}\). The three \(A_2^3\) rows together cost at most \(600q^{24}\), using \(2Q^8\) for either degree-three group over parameter \(Q\) and the indicated central and permutation factors. The \(D_4\) and triality rows together cost at most \(300q^{30}\), using the full listed central factors or the cancellation with the denominators in the torus orders.
* The two torus normalizers together are bounded by \(51840(q+1)^6+648(q^2+q+1)^3\). The symplectic row costs at most \(6q^{36}\), and the degree-three product with \(G_2\) costs at most \(2q^{22}\). Allow six copies of \(q^{14}\) for \(G_2\) alone, twelve of \(4q^8\) for projective degree three, and three of \(3^6|\mathrm{SL}_3(3)|\) for the local type.
* The three Fischer groups at \(q=2\) have total order below \(3\cdot 7\cdot10^{13}\). The other isolated groups in Tables 2 and 3 cost less than \(100\cdot10^9\) together. All these allowances sum to less than \(2000q^{39}\) even at 2.

Divide the order sum by \(|G|\ge q^{78}/5\), multiply by \(Y^2\), and add the parabolic estimate. For \(d\ne5\) use \(h=0\), for \(d=5\) use \(h=2\). The respective upper bounds at 2 are \(13071051/16777216\) and \(848223/2097152\), both below \(4/5\).

### Remaining classes in rank 7

Use [Craven, Theorem 1.1 and Tables 1.1, 1.2 and 4.1](https://arxiv.org/pdf/2201.07081), also summarized by [Burness–Korhonen, Remark 2.16(f)](https://arxiv.org/pdf/2503.03423#page=15). Allow \(500+2q\) listed nonparabolic classes, each of order at most \(16q^{79}\). To check the loose bound, Table 1.1 has fewer than 40 rows with at most four classes per row and orders below \(10^{12}\). Table 4.1 outside parabolics and subfields has fewer than 50 rows with at most four classes per row. The largest powers are \(q^{79}\) for the two \(E_6^\pm\) types with a one-dimensional torus and \(q^{69}\) for \(A_1 D_6\). For the former cancel the order divisor of the simple \(E_6^\pm\) against the listed diagonal factors. The linear and unitary degree-eight rows have order at most \(32q^{63}\), the torus rows at most \(2903040(q+1)^7\). The smaller rows obey the bound even allowing the full automorphism group of the ambiguous degree-three socle. Subfield types cost at most two classes per field with order at most \(2q^{133/2}\).

There can also be unlisted classes with socles \(\mathrm{PSL}_2(t)\), \(t=7,8,9,13\). No class-count assumption is made for these. Their orders are at most 3000 by the automorphism group orders. By [Menezes–Quick–Roney-Dougal, Lemma 3.1(ii) and (3)](https://research-repository.st-andrews.ac.uk/bitstream/handle/10023/5658/probsimple.pdf%3Bsequence%3D1#page=9) their sum of reciprocal indices is at most
\[
 \frac{6\cdot3000\log_2(3000)}7 \frac{10}{|\mathrm{SL}_8(q)|}
 < 2\cdot10^6 q^{-63},
\]
using \(|\mathrm{SL}_8(q)|>q^{63}/2\). Thus use
\[
 \sum_{[M]\text{ nonparabolic}}[G:M]^{-1}
 \le48(500+2q)q^{-54}+2\cdot10^6q^{-63}
\]
since \(|G|\ge q^{133}/3\). Multiplication by \((18q^{13})^2\) and addition of the parabolic estimate with \(h=6\) gives at most \(461657633841/8796093022208<1/10\).

### Rank 8, all classes at once

Use the explicit reciprocal-index bound of [Harper–Quick, p. 9](https://arxiv.org/pdf/2601.16650#page=9), from [Menezes–Quick–Roney-Dougal, pp. 8–10 of the preprint](https://research-repository.st-andrews.ac.uk/bitstream/handle/10023/5658/probsimple.pdf%3Bsequence%3D1#page=8). For the simple group it gives
\[
 \sum_{[M]}[G:M]^{-1}<
 \frac{50+\log q}{q^{57}}+
 \frac{360q^{56}\log q\log(12q^{56}\log q)}{7|\mathrm P\Omega_{16}^+(q)|}.
\]
This avoids assuming a complete classification of the almost simple maximals. Use \(\log_2 q\le q,\ \log_2(12q^{56}\log_2 q)\le61q\) and \(|\mathrm P\Omega^+_{16}(q)|\ge q^{120}/8\). After multiplication by \((200q^{14})^2\) this is at most \(1829375/29360128<1/10\).

All endpoint comparisons extend to every \(q\ge2\) because after bounding the logarithms each term is a positive multiple of \(q^{-i}(1+1/q)^j\) with \(i>0,\ j\ge0\), or a sum of such terms. This concludes the four family arguments. `python -B e_check.py` reruns the root calculations and the rational comparisons. It uses the cited classification, algebraic group arguments and index bounds as mathematical inputs.

## Conventions for the two rank-six tables

Use [Craven's errata of 22 April 2025](https://web.mat.bham.ac.uk/D.A.Craven/docs/papers/maxf4e62307errata.pdf) alongside [the tables](https://arxiv.org/pdf/2103.04869). The errata concern the publication. Some corrections are already visible in the linked preprint.

* In Table 10 divide the torus accompanying \(\mathrm{P}\Omega^+_8(q)\) by \(e'=(3,q+1)\) as well as the indicated \(d\)-factors. This can only reduce the order estimate. Here \(d=(2,q-1)\). Indeed \(d^4\) cancels the square from the two torus factors and the divisor \((4,q^4-1)=d^2\) in the orthogonal order. The permutation factor is 6. The result is at most \(6q^{28}(q+1)^2\).
* The corrected Table 9 entry with unipotent radical of order \(q^{31}\) has two \(q-1\) factors and a diagonal central quotient, as in item (iv) of the errata. It is a novelty for an outer extension and is not a maximal class of the simple group. It is omitted.
