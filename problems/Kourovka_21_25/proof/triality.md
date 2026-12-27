# The Steinberg triality groups \({}^3D_4(q)\)

Let \(G={}^3D_4(q)\), \(q\ge2\), with order
\[
 g=q^{12}(q^8+q^4+1)(q^6-1)(q^2-1).
\]
We treat odd nondefining primes. All other pairs are covered in [the main proof](solution.md).

**Two uses of the \(D_4\) diagram.** Fix a pinning and let \(\gamma\) be a three-cycle of the outer nodes, defined over the prime field. Write \(F_q\) for split Frobenius. In [the split orthogonal proof](d4plus.md) the fixed-point map is \(F_q\) and \(\gamma\) transports a pair of Sylows by an automorphism of the simple quotient. Here the fixed-point map itself is \(\gamma F_q\). The choice of inverse cycle is immaterial, since the two are diagram-conjugate. We choose the direction giving the character pullback in `triality.py`. The coset \(W\gamma^*\) in this chapter never parametrizes split rational tori. See [Steinberg, §§2–3](https://doi.org/10.4153/CJM-1960-054-6) and [the conventions for pullback and central isogenies](reductive.md).

## 1. Primes at least five

The order for \(q\) modulo \(r\) is \(d\in\{1,2,3,6,12\}\). In the standard rational-torus construction in the adjoint algebraic group of type \(D_4\), the field and graph endomorphism acts on the character lattice of a suitable torus by \(qA\), with \(A=w\tau\) in the Weyl coset of triality. One can use the adjoint form directly. The triality map permutes the three nonidentity elements of the algebraic simply connected center in odd characteristic, so the diagonal index is one. In characteristic two the center has just one geometric point. Thus in either characteristic the endomorphism \(F-1\) of the center on geometric points has trivial kernel and cokernel. The simply connected and adjoint fixed groups identify, which also explains the use of connectedness in the simply connected group in §3. At odd primes the root and weight lattices agree after localization, since their index is four. Lang–Steinberg gives the indicated torus for every \(w\). Its rational points have order \(|\det(qA-I)|\) and their normalizer as an algebraic torus, taken in the finite group, has quotient of order at most \(|C_W(A)|\).

`triality.py` uses the simple-root basis with central node 1 and the graph permutation \((0\,2\,3)\). Starting with the simple reflections \(s_i=I-e_i C_{i,*}\) for the Cartan matrix \(C\), it generates the 192 Weyl matrices and the 24 roots. The words below multiply reflections in listed order, followed by the graph permutation. The entries of the table are checked by integer matrix operations.

| \(d\) | \(w\) | order \(h\) of \(A\) | torus order \(T\) | \(\lvert C_W(A)\rvert\) |
|---:|---|---:|---|---:|
| 1 | identity | 3 | \((q-1)(q^3-1)\) | 12 |
| 2 | 010210 | 6 | \((q+1)(q^3+1)\) | 12 |
| 3 | 01021310 | 3 | \((q^2+q+1)^2\) | 24 |
| 6 | 0103 | 6 | \((q^2-q+1)^2\) | 24 |
| 12 | 01 | 12 | \(q^4-q^2+1\) | 4 |

The \(r\)-part of \(T\) is the full \(r\)-part of \(g\), by factoring the order into cyclotomic factors and using \(r\ge5\). We need nontriviality of root characters on rational torsion. Here is a uniform check even for small \(r\). For each root \(\beta\), set
\[
 V(x)=\sum_{i=0}^{h-1}(x A)^i.
\]
The code constructs and checks Bézout identities over \(\mathbb Q[x]\) for the four entries of \(V(x)\beta\) together with \(\Phi_d(x)\), with right side one. The only denominator primes are 2 and 3. Thus \(V(q)\beta\ne0\bmod r\), whereas \(V(q)(qA-I)=0\bmod r\). The root cannot lie in the image of \(qA-I\) on the character lattice modulo \(r\). The character group of the rational \(r\)-torsion is precisely this cokernel, by duality between characters and torus points killed by \(r\). Consequently no root is trivial on that torsion.

## 2. Elements with small centralizer

Here and below we use [the structural facts](reductive.md). For every odd nondefining prime \(r\) dividing \(g\) there is a nonidentity \(r\)-element \(x\) with at most one pair of opposite roots taking value one. For \(r\ge7\) take a uniformly random point of the rational \(r\)-torsion just considered. Each of the twelve pairs has probability \(1/r\) of taking value one. The mean \(12/r\) is less than two, and the identity has all twelve pairs.

For \(r=3,5\) the order of \(q\bmod r\) divides two. For 5 this follows by intersecting the possible orders above with the divisors of four. Choose \(\epsilon\in\{1,-1\}\) with \(Q=\epsilon q\equiv1\bmod r\), and use the torus with action \(Q\tau\), possible because \(-I\in W(D_4)\). Put \(m=9\) for 3 and \(m=5\) for 5. We have \(Q^3\equiv1\bmod m\). In the adjoint root basis prescribe simple-root values as powers of a primitive \(m\)-th root of unity. Set the middle exponent to zero and put \(1,Q^2,Q\) on the three outer nodes in cycle order, so \(v_i=Qv_{\tau i}\). This gives a rational point of order \(m\). The outer coordinates of every positive root except the central simple root are a nonempty subset of the three nodes with coefficients one, by the roots \(e_i\pm e_j\) of \(D_4\). Singles and pairs have nonzero sum modulo \(r\), and the triple has sum 3 modulo \(m\), including \(Q=1,4,7\bmod9\). This proves the assertion.

The simply connected and adjoint finite groups agree here. In the simply connected realization the semisimple centralizers are connected, and the centralizer has at most one positive root. Thus \(|C_G(x)|_p\le q\), where \(p\) is the defining prime.

## 3. Products hitting a cyclic torus

Use [Guralnick–Malle, Proposition 2.11 and Table 6](https://arxiv.org/pdf/1005.3756#page=9). The proposition supplies a cyclic subgroup \(T\) of order \(L=q^4-q^2+1\) with \([N_G(T):T]=4\), and the only class of maximal overgroups is represented by this normalizer. In fact there is only one such overgroup. If \(T\le N_G(T')\) for a conjugate \(T'\), its image modulo \(T'\) is trivial by odd order, so \(T=T'\).

Every prime \(r\mid L\) has \(\operatorname{ord}_r(q)=12\). Indeed \(L\) is prime to 6 and \((q^2+1)L=q^6+1\), with \(\gcd(q^2+1,L)\mid3\). Write \(T_0\) for the rational points of the last torus in §1. Both \(T_0\) and \(T\) have order \(L\), with full Sylow \(r\)-subgroups by the order formula. Those Sylows are conjugate and hence cyclic. By the root test of §1 no root is trivial on the order-\(r\) subgroup in \(T_0\). Its generator is regular and has finite centralizer exactly \(T_0\) by connectedness in the simply connected realization. Conjugate the order-\(r\) subgroup of \(T\) to this subgroup. Since \(T\) is abelian its conjugate lies in \(T_0\), hence equals \(T_0\). This proves self-centralization and regularity of every generator \(z\) of \(T\).

For clarity, the only character degree information required is
\[
 v(\chi(1))\le7 \quad(\chi\ne {\rm St}),\qquad v({\rm St}(1))=12,
\]
where \(v\) extends the \(p\)-adic valuation with \(v(q)=1\). Use [Lübeck's generic ordinary degree tables](https://www.math.rwth-aachen.de/~Frank.Luebeck/chev/DegMult/index.html?LANG=en), the adjoint triality files for [even](https://www.math.rwth-aachen.de/~Frank.Luebeck/chev/DegMult/tables/PhiDegreesAndMultiplicities3D4ad_0mod2.txt) and [odd](https://www.math.rwth-aachen.de/~Frank.Luebeck/chev/DegMult/tables/PhiDegreesAndMultiplicities3D4ad_1mod2.txt) \(q\). Apart from the single row \(q^{12}\) of multiplicity one, every degree is a product of cyclotomic polynomials times \(q^j\) or \(q^j/2\) with \(j\le7\). These polynomials are \(p\)-units. The Steinberg degree identifies the exceptional row. [The checker](triality.py) checks the shapes and both polynomial sums of squares against \(g\). The completeness of the tables is an input.

For odd nondefining primes \(r,s\) choose \(x,y\) as in §2, using the same class if \(r=s\). When a prime divides \(L\) choose a representative of that prime order in \(T\). For every generator \(z\) the number of products from \(x^G,y^G\) equal to \(z\) is
\[
 \frac{g}{|C_G(x)|\,|C_G(y)|}
 \sum_{\chi\in\mathrm{Irr}(G)}
 \frac{\chi(x)\chi(y)\chi(z^{-1})}{\chi(1)}.
\]
The prefactor has valuation at least 10. Every non-Steinberg summand after multiplication has positive valuation by integrality of character values. The Steinberg value on a semisimple element is the signed \(p\)-part of its centralizer order. Its term after multiplication therefore has valuation zero, since \(z\) is regular. The count cannot vanish.

If either prime is absent from \(L\), no such pair in the normalizer could have that order, since both elements have odd order. Otherwise the intersection of each class with \(T\) has size at most four. Any conjugator between two points of that intersection must normalize their common connected algebraic centralizer and hence \(T\). The two intersections give at most 16 products inside \(T\). For \(q\ge3\), \(L\ge73\) and \(\varphi(L)>16\), since its primes are at least 13 and a composite gives at least \(12^2\) generators. For \(q=2\) we have \(L=13\), and the same class on both sides gives at most \(\binom{5}{2}=10<12\) products, by commutativity. In every case some generator occurs as a product for which at least one factor is outside \(N_G(T)\). No other maximal subgroup contains that generator. The pair generates \(G\), and enlarging each element to a Sylow proves the claim.
