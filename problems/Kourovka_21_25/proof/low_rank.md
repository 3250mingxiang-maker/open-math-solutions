# The remaining small symplectic and orthogonal dimensions

This continues [the dimension estimates](rank_bounds.md). For the classical inputs use [Bray, Holt and Roney-Dougal, Theorem 2.1.1 and Chapter 8](https://doi.org/10.1017/CBO9781139192576) (BHRD). The [row inventory](classical_rows.md) gives the field conditions, covering orders, multiplicities and ordinary subgroup choices used below, with a [direct comparison](verify_bhrd_atlas.py) to ClassicalMaximals 1.4. We take the acting group to be the simple group itself. Only inverse images of its maximals are counted in the indicated matrix cover. Odd-order Sylows lift uniquely in their inverse images through the central 2-kernel. The simple quotient is the group in which we require generation.

Use the previously known results for the prime 2 and the defining prime. For every other prime \(r\), use the block description in [the large-dimension note, §2](large_rank.md) with \(k=\mathrm{ord}_r(q^2)\), sign \(\epsilon\), multiplicity \(t\), and fixed dimension \(a\). There is no determinant-one restriction on the base in these types. The characteristic-base argument works even in these small dimensions, since on a moved block cycle a single coordinate vector contradicts \((\pi-1)^2=0\). We use
\[
 |N_G(P)|\le |I_a| t! (2k(q^k-\epsilon))^t,\qquad Y=|N_G(P)|/|P|
\]
for \(G=\mathrm{Sp}_n\) or \(\Omega_n\), with \(I_a\) the full isometry group of the fixed space. In odd orthogonal dimension the factor \(|I_a|\) can be halved since the central \(-I\) is outside the special group. For the displayed bound one can first bound the normalizer of the elementary abelian toral subgroup \(E\) killed by \(r\) in the full group, as in that note.

We bound the probability that two independent uniform Sylows lie together in some maximal subgroup. For a representative \(M\) use \(f_M(P)=\Pr(P^g\le M)\). If \(M\) contains a full Sylow, identification of the Sylows of \(M\) with the ambient ones it contains gives
\[
 [G:M]f_M(P)=|N_G(P)|/|N_M(P_0)|,\qquad P_0\in{\rm Syl}_r(M).
\]
The upper bound holds also when the left side is zero. See `SylowUniform.local_normalizer_bound`. In particular the diagonal cost \([G:M]f_M(P)^2\) is at most \(Y^2|M|/|G|\). Summing the diagonal costs suffices by Cauchy–Schwarz. Where we directly count common subspaces or quadratic forms we give a bound for **any** pair, so no diagonal reduction for that part is needed. All estimates below are decreasing upper bounds once the stated threshold is reached, as can be seen by dividing out the leading powers of \(q\). The exact endpoint checks are in `low_rank.py`.

## 1. Symplectic dimension 4, \(q\ge17\)

Use BHRD Tables 8.12–8.14. We have \(Y\le(q+1)^2\). Indeed for \(k=1\) use \(8(q+1)^2/9\) and for \(k=2\) use \(4(q^2+1)/5\).

* Each of the two parabolic actions has degree \((q+1)(q^2+1)\). At most four lines and at most four totally isotropic planes are invariant. For split blocks the four distinct coordinate characters give four lines and one choice of a line in each pair for a maximal isotropic plane. For nonsplit blocks the irreducibles are nondegenerate. The combined contribution is at most \(32/q^3\).
* For \(\mathrm{Sp}_2(q)\wr S_2\) only \(k=1\) can contribute. Its local Sylow normalizer contains the two tori, of combined order \((q-\epsilon)^2\). For \(\mathrm{Sp}_2(q^2).2\) only \(k=2\) can contribute, since otherwise the subgroup order is short one copy of \((q-\epsilon)_r\). Its local normalizer contains a torus of order \(q^2+1\). The displayed ratio is therefore at most 8 for both classes. In even characteristic the two orthogonal classes have the same bounds. Indeed \(O_4^+(q)\) has a subgroup of index two isomorphic to \(\mathrm{SL}_2(q)\times\mathrm{SL}_2(q)\), and \(O_4^-(q)\) one isomorphic to \(\mathrm{SL}_2(q^2)\), by the \(D_2\) isomorphisms. The two odd Sylow and torus calculations therefore apply directly. This counts both classes even if one subsequently fuses them with other types by a graph automorphism. Each index is at least \(q^4/3\) by the orders, giving a total of at most \(768/q^4\).
* All remaining orders summed with multiplicity cost at most \(9q^5+6q^4+q^3+20000\). For subfields use \(4(q^5+q\,q^{10/3})\le8q^5\), allowing two classes and index two over the smaller symplectic group. A Suzuki subgroup costs \(q^5\). The two linear and unitary types cost at most \(3q^4\) each. The variable \(\mathrm{SL}_2\) costs \(q^3\). The symplectic-type normalizers and the alternating or symmetric covers cost at most \(2\cdot3840+2\cdot1440+720+5040<20000\) by [the class inventory, §3](classical_rows.md), even retaining the special degree-seven case.

Thus the sum is at most
\[
 32/q^3+768/q^4+
 \frac{(q+1)^4(9q^5+6q^4+q^3+20000)}{q^4(q^2-1)(q^4-1)}
 <3/4.
\]

## 2. Symplectic dimension 6 and odd orthogonal dimension 7, \(q\ge7\)

Use BHRD Tables 8.28–8.29 and 8.39–8.40. The odd orthogonal case here only needs odd \(q\). Both orders are at least \(9q^{21}/20\). By the normalizer formula we have
\[
\begin{array}{c|c|c}
 k & (t,a)\text{ in symplectic type} & Y\text{ in either type}\\\hline
 1 &(3,0)&\le 48(q+1)^3/27\le 3q^3\\
 2 &(1,2)&\le 4q^3(q^2+1)/5\le q^5\\
 3 &(1,0)&\le 6(q^3+1)/7.
\end{array}
\]
The odd orthogonal fixed dimensions are one larger. In both families \(r\ge 2k+1\).

**Invariant spaces.** The three totally isotropic or singular actions of dimensions \(1,2,3\) have degrees at least \(q^5,q^7,q^6\), respectively, by the flag products in [the large-dimension note, §4](large_rank.md). The corresponding invariant counts for an individual \(E\) are at most \(q+1,12,8\). Indeed the split \(k=1\) blocks give \(2^j\binom3j\) choices. For \(k=2\) the four-dimensional irreducible is nondegenerate, and the fixed symplectic plane or orthogonal 3-space gives \(q+1\) singular lines and no larger totally isotropic or singular space. For \(k=3\) one gets at most the two singular halves, with no additional singular line.

For symplectic nondegenerate 2-spaces there are at most three choices. For odd orthogonal nondegenerate spaces of dimensions \(1,2,3\) there are at most \(q^2+q+1,q^2+q+1,3\) choices, respectively. For \(k=2\) these are subspaces of the fixed 3-space. Otherwise there is just a fixed line and the moving nondegenerate summands of dimension at most three can only be individual planes from \(k=1\), possibly with this line adjoined. Each nondegenerate orbit in dimension \(j\) has size at least \(q^{j(n-j)}/4\), by dividing the full group order by the two isometry orders on the orthogonal summands. In the orthogonal case the normalized numerator is at least \(2(9/10)\) and the two normalized denominator factors have product at most \(4(1+1/q)\). Counting with the smallest orbit size already allows all signs. Larger invariant subspaces can be replaced by perpendicular spaces and degenerate ones by their radicals.

For even symplectic characteristic add at most \(2q^4/(q^6-q^3)\) for a common quadratic refinement, since the fixed dimension is at most 2. Altogether an upper bound in either family is
\[
 A=\frac{(q+1)^2}{q^5}+\frac{144}{q^7}+\frac{64}{q^6}
 +\frac{36}{q^8}+\frac{2q^4}{q^6-q^3}
 +4(q^2+q+1)^2(q^{-6}+q^{-10})+36q^{-12}.
\]

**Other entries.** The following list accounts for the remaining orders before division by the ambient order.

* At most two \(G_2(q)\) classes, each below \(q^{14}\), can contribute only when \(k=3\). At \(k=2\) the prime is absent. At \(k=1\), writing \(b=v_r(q^2-1)\), their valuation is \(2b+v_r(3)\) against \(3b+v_r(3)\) in the ambient group.
* Quadratic subfields cost at most \(4q^{11}\) together. They cannot contribute at \(k=2\) since the order of the subfield size modulo \(r\) would be 8. The remaining subfields cost at most \(4q^8\) using at most \(q\) parameters and degree at least three.
* In symplectic type put \(u=q^{-1}\). In units of \(q^9\), the wreath product costs at most \(6(1-u^2)^3\). The two degree-three linear and unitary terms together cost at most \(2(1-u^2)((1-u)(1-u^3)+(1+u)(1+u^3))=4(1-u^2)(1+u^4)\le4\). The cubic extension \(\mathrm{Sp}_2(q^3).3\) has order \(3q^3(q^6-1)\), contributing \(3(1-u^6)\). The tensor and variable \(\mathrm{SL}_2\) terms contribute at most \(2u^3+u^6\) together. The sum is at most \(13-6u^2+2u^3+u^6<13\). For \(k=2\) we have \(\operatorname{ord}_r(q)=4\) and \(r\ge5\), so \(r\) divides none of the permutation factors, \(q^2-1\), \(q^3\pm1\) or \(q^6-1\). The aggregate charge in the next display is therefore valid.
* Allow \(10^7\) for the remaining fixed groups in either family. In Table 8.29 there are at most two copies of \(2.J_2\), of order 1209600 each. The other constant rows cost at most \(12\cdot24192\) in total, using the larger alternative for each socle in [the inventory, §4](classical_rows.md). In the odd orthogonal case allow two copies each of \(2^6.S_7,\mathrm{Sp}_6(2),S_9\), including the monomial classes by this bound.

We get the strict estimate
\[
 A+\frac{20}{9q^{21}}\left[
 2q^{14}\Big(\frac{6(q^3+1)}7\Big)^2+
 9q^6(4q^{11}+13q^9)+q^{10}(4q^8+10^7)\right]<7/10 .
\]

## 3. Both signs in orthogonal dimension 8, \(q\ge5\)

For minus type use BHRD Tables 8.52 and 8.53. The plus case is proved separately below. Work with \(\Omega_8^\pm(q)\) of order at least \(9q^{28}/20\). Use the subspace estimate `lines + moving` from [the dimension note, §3](rank_bounds.md), which is independent of the non-subspace fixed point ratio theorem. The estimates use uniform conjugation by the full isometry group and the smallest orbit for each kind of subspace. This gives independent uniform Sylows, since \(\Omega\) is normal and Sylows are conjugate under \(\Omega\). In characteristic two this covers also stabilizers of nonsingular lines, by the minimal-space argument in [the large-dimension note, §4](large_rank.md).

### Plus sign

Use [the split dimension-eight proof](d4plus.md). There the diagram cycle transports events in the simple quotient. The fixed-point group remains split throughout. See [the separate definition for the twisted family](triality.md). The three subspace events together with all remaining order charges give a bound below \(9/10\).

### Minus sign

Here \(Y\le8q^4\) except when \(k=2\). For \(k=1\) use \(96(q+1)^4/27\), for \(k=3\) the same bound as for plus type, and for \(k=4\) use \(8(q^4+1)/17\) since \(r\equiv1\bmod8\). At \(k=2\) the unique negative four-block leaves a plus four-space. The normalizer of \(E\) contains a reflection or symmetry on that space, so we halve the full-group bound by the same reflection or Dickson-invariant argument as in [plus type](d4plus.md). Consequently
\[
 |N_G(P)|\le 4q^6(q^2+1)<5q^8,\qquad Y\le q^8.
\]

Two improvements to the moving-space estimate are used. There is no singular four-space in minus type. For the mixed term in dimension one, a fixed space has dimension at most four and contains at most \((q+1)^2\) singular lines, by the four-dimensional plus count. Thus at the endpoint 5 we replace the singular line term by \(4(12(q+1)^2+36)/q^6\) and drop the singular four-space term. The new term is decreasing, as are the retained bounds. The code also evaluates the resulting terms individually as a cross-check.

Outside subspace classes the odd-degree subfields cost at most \(2q^{10}\) together using \(q^{28/3}+q\,q^{28/5}\). The degree-three projective linear or unitary classes in Table 8.53 have multiplicity \((2,q-1)\) for the applicable sign when \(p\ne3\), and are absent when \(p=3\). Their cost is below \(2q^8\), so we retain the looser \(8q^8\) in the endpoint calculation. For these use \(Y\le q^8\).

The remaining class \(M=\Omega_4^-(q^2).2\) has order at most \(2q^{12}\). For \(k\ne2\) we already have \([G:M]f_M(P)\le8q^4\). For \(k=2\), if a full Sylow occurs, the odd Sylow in the normal subgroup \(\mathrm{PSL}_2(q^4)\) lies in a split torus of order at least \((q^4-1)/2\). Thus the local normalizer ratio gives
\[
 [G:M]f_M(P)\le 10q^8/(q^4-1)\le11q^4 .
\]
Adding
\[
 \frac{20}{9q^{28}}\left[q^{16}(2q^{10}+8q^8)+121q^8\cdot 2q^{12}\right]
\]
to the refined subspace charge gives a bound below \(4/5\).

## 4. Endpoint and smaller-field checks

`python -B low_rank.py` verifies the four strict endpoint inequalities, then reconstructs the required smaller models and replays their stored permutation witnesses from `grid.jsonl`. The smaller parameters are \(3\le q\le16\) in symplectic dimension 4, \(q=2,3,4,5\) in symplectic dimension 6, \(q=3,5\) in odd orthogonal dimension 7, and \(q=2,3,4\) for each sign in even dimension 8. It checks the ambient simple orders, all prime pairs, and all orbit lower bounds in **21 models and 325 pairs**. These are a subset of the permutation grid. The derived group at \(\mathrm{Sp}_4(2)\) is alternating. In even characteristic the odd orthogonal group is symplectic. The still smaller classical dimensions reduce to type A or are nonsimple. This completes the coverage of symplectic and orthogonal groups, subject to the cited tables and the calculations in the earlier notes.
