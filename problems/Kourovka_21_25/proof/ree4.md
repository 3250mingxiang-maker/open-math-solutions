# Large Ree groups and the Tits simple group

This is a handwritten argument using maximal subgroup data and a small exact calculation. Write \(G={}^2F_4(q)\) with \(q=2^{2m+1}\ge8\), \(x=2^m\), so \(q=2x^2\). Its order is
\[
 g=q^{12}(q^6+1)(q^4-1)(q^3+1)(q-1).
\]
Use [the diagonal normalizer estimate](G2.md) with \(P\) a Sylow \(r\)-subgroup for \(r\) odd and \(Y=|N_G(P)|/|P|\). The prime 2 is covered by the published result. We treat the Tits group in §2, independently of the large-field inequalities.

## 1. Toral cases

For \(r\ge5\), the following polynomials \(u\) with powers \(a\) give the full odd part of \(g\) on multiplying \(u^a\). Such an \(r\) divides exactly one \(u\). Indeed the unsplit factors are \(\Phi_i(q)\) for \(i=1,2,4,6,12\), so the order of \(q\) modulo \(r\) distinguishes them. The two factors of \(\Phi_4\) differ by \(4x\), and those of \(\Phi_{12}\) differ by \(4x(q+1)\), coprime to \(\Phi_{12}(q)\) at odd primes.

| \(u\) | \(a\) | Weyl centralizer order |
|---|---:|---:|
| \(q-1\) | 2 | 16 |
| \(q+1\) | 2 | 48 |
| \(q\pm2x+1\) | 2 | 96 |
| \(q^2-q+1\) | 1 | 6 |
| \(q^2+q+1\pm2x(q+1)\) | 1 | 12 |

The same method as in [the triality note](triality.md) applies with the basic Ree endomorphism. More precisely, in the simple-root basis ordered long, long, short, short, use the matrix \(D\) reversing the four coordinates and sending long simple roots to twice the corresponding short roots and short roots to the corresponding long roots. This is the standard exceptional isogeny on characters, with \(D^2=2I\). The rational torus construction uses the matrices \(xA\) for \(A=wD\), \(w\in W(F_4)\).

`ree4.py` generates all 1,152 Weyl matrices and 48 roots, verifies the conjugation of the simple reflections by \(D\), and finds representatives with \(\det(I-xA)=u^a\) as polynomial identities. The log gives words using nodes numbered from 0. The rational torus normalizer modulo torus has order at most the displayed centralizer order. To justify using this for the Sylow normalizer the code finds an even \(h\) with \(A^h=2^{h/2}I\) and tests, for every root \(\beta\), that the entries of
\[
 \sum_{j=0}^{h-1} x^j A^j\beta
\]
together with \(u\) have a Bézout identity with right side one and denominator primes in \(\{2,3\}\). The preliminary polynomial remainders modulo \(u\) introduce only powers of two into denominators. At the indicated \(x\) modulo \(r\), \(xA-I\) is singular since \(u\) vanishes. As \((xA)^h\) is scalar it must be the identity there. The displayed operator annihilates the image of \(xA-I\), so no root vanishes on the rational \(r\)-torsion of the torus. Its connected centralizer is the torus, just as in the triality argument. Thus \(Y\le |C_W(A)|u^a/(u_r)^a\). For \(a=2\) this is at most \(96(13q/8)^2/25\), since \(2x/q\le1/2\). For \(a=1\) it is at most \(12\cdot2q^2/5\). Both give \(Y\le11q^2\).

## 2. The small simple group \({}^2F_4(2)'\)

Use Thomas Breuer's [GAP Character Table Library 1.3.11](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/), distributed here as [the original source archive](sources/ctbllib-1.3.11.tar.gz). The `Maxes` entry in `data/attr_maxes.json` for `2F4(2)'` gives eight maximal classes of the simple group of order 17,971,200. [The verifier](verify_bhrd_atlas.py) reads the ordinary table in `ctotwis1.tbl` and the centralizer order at the identity for each subgroup. Entries 2 and 7 use `ConstructPermuted` on `L3(3).2` and `A6.2^2`. Their fusion maps differ from those of entries 1 and 6, so both copies are retained in each case. The table below groups the equal orders. The last column gives \(Y_M=|N_M(P)|/|P|\) when the **full** odd Sylow order divides \(|M|\). These ratios follow from the group structures as explained below.

| Order | Classes | Structure or role | \((r,Y_M)\) |
|---:|---:|---|---|
| 11,232 | 2 | \(\mathrm{L}_3(3).2\) | \((3,8),(13,6)\) |
| 10,240 | 1 | point | none |
| 7,800 | 1 | \(\mathrm{L}_2(25)\) | \((5,12),(13,2)\) |
| 6,144 | 1 | line | none |
| 1,440 | 2 | \(\mathrm{Aut}(A_6)\) | none |
| 1,200 | 1 | \(5^2:4A_4\) | \((5,48)\) |

In \(\mathrm{L}_3(3)\) the normalizer of the upper unitriangular group is the flag stabilizer, of order \(27\cdot4\), and the order-13 torus has normalizer \(13:3\) by the degree-three field action. The index-two extension doubles both normalizers by Sylow conjugacy. In \(\mathrm{L}_2(25)\) use the point stabilizer for the defining prime and the dihedral normalizer of the nonsplit torus for 13. The last row has a normal Sylow 5-subgroup.

The ambient \(Y\) is the maximum of the local \(Y_M\) since the full normalizer is contained in a maximal subgroup. Counting Sylows in \(M\) gives the exact diagonal contribution \(|M|(Y/Y_M)^2/|G|\). The sums for \(r=3,5,13\) are \(1/800,35/4992,33/6400\). This proves the assertion for the Tits group. In the index-two full group at 2 the normalizer ratio for 3 is therefore 16.

## 3. The prime three at \(q\ge8\)

Use [Wilson, *The Finite Simple Groups*, Theorem 4.5, especially (vi)](https://doi.org/10.1007/978-1-84800-988-2) for the list attributed to Malle, together with [Burness–Korhonen, Remark 2.16(c) and the proof of Proposition 5.3](https://arxiv.org/pdf/2503.03423). Include the three additional conjugacy classes of \(\mathrm{PGL}_2(13)\) at \(q=8\). The additional unitary class in the full group at 2 is not a ninth maximal class of the simple Tits group. The simple group and its extension have separate entries in the library used in §2.

The symplectic extension \(\mathrm{Sp}_4(q).2\) has order
\[
  2q^4(q^2-1)(q^4-1)<2q^{10}.
\]
Since \(q=2^{2m+1}\) is \(-1\bmod3\), the two factors have 3-parts \(3^a\) each, with \(3^a=(q+1)_3\). The ratio to the required Sylow order \(3^{2a+1}\) on 3-parts is \(1/3\). It contributes no class to the induction on 3-normalizers. The three extra classes at 8 have order \(2184=2^3\cdot3\cdot7\cdot13\), also short of a full Sylow 3-subgroup.

Let \(3^a=(q+1)_3\). Then \(g_3=3^{2a+1}\). Comparing orders, a maximal subgroup containing the normalizer of \(P\) must be of type \(\mathrm{SU}_3(q).2,\mathrm{PGU}_3(q).2,(q+1)^2.\mathrm{GL}_2(3)\), or a subfield group. Subfields reduce by induction, with the full group at 2 covered by §2. The torus normalizer gives at most \(16(q+1)^2/3^{2a}\). For the two index-two extensions we need at most twice the ratio in the corresponding unitary group by the normal subgroup argument in [the structural appendix](reductive.md).

For \(\mathrm{SU}_3(q)\) the calculation is in [the \(G_2\) note](G2.md). In \(\mathrm{PGU}_3(q)\), take the diagonal \(3^a\)-torsion modulo scalars, extended by a coordinate cycle. This is Sylow. If \(a\ge2\) the base is characteristic, since \((\pi-1)^2\) on a single coordinate exponent gives a permutation of \((1,-2,1)\), nonconstant modulo \(3^a\). Lifting the base recovers the three coordinate lines, so the normalizer is monomial and the ratio is at most \(6(q+1)^2/3^{2a+1}\). If \(a=1\) this is a nonabelian group of order 27 and exponent three. Its projective centralizer is its center. Indeed a centralizing element must permute the coordinate lines, then fix them individually since \(S_3\) acts faithfully on the diagonal group modulo scalars. A diagonal element commuting projectively with the cycle has successive ratios equal to the same cube root of unity. This gives just the center of order three. As before the normalizer ratio divides the 3-prime part 16 of \(|\mathrm{GL}_2(3)|\). All these estimates give \(Y\le11q^2\).

## 4. Summing the orders

The two parabolics have orders \(q^{10}(q-1)|\mathrm{Sz}(q)|\) and \(q^{11}|\mathrm{GL}_2(q)|\). The following bound charges the classes, respectively, to the two parabolics, the two unitary types, \(\mathrm{Sz}(q)\wr S_2\), \(\mathrm{Sp}_4(q).2\), subfields, torus normalizers and the correction at 8:
\[
 \sum_{[M]} |M|\le 2q^{16}+q^{15}+8q^8+4q^{10}+2q^{10}
                       +2q^{10}+1000q^2+3\cdot2184.
\]
Indeed subfield parameters are at most \(q^{1/3}\), with at most \(q\) choices, and the torus normalizers have order \((q+1)^2\cdot48\), \((q\pm2x+1)^2\cdot96\) or \((q^2+q+1\pm2x(q+1))\cdot12\), one class per entry and sign where present. Multiplying by \(121 q^4/g\), even using \(g\ge q^{26}(1-q^{-1})(1-q^{-4})\), yields a decreasing bound below \(1/100\) already at 8. The exact check is in `ree4.py`. Thus the diagonal criterion and Cauchy–Schwarz give the asserted generation for every prime pair.
