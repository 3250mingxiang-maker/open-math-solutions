# Explicit reduction to dimensions below 9 and extra coverage of symplectic dimension 8

This note continues [the large-rank proof](large_rank.md). It gives a computer-assisted argument for all simple symplectic groups in dimension at least 8, all odd orthogonal groups in dimension at least 9, and both signs of even orthogonal groups in dimension at least 10. Use the earlier theorems for primes 2 and the defining prime. For the other primes the proof for \(n\ge96\) is in that note. Below that dimension we use the same block analysis and inequality (2), plus exact arithmetic and explicit witnesses. Neither the finite group theory nor the whole deduction has been formalized in Lean.

## 1. What is checked

`coverage.py` computes all 174 pairs of dimension and family in this range, allowing odd orthogonal groups only in odd characteristic. In `coverage.json`, the labels `S,B,+,-` mean symplectic, odd orthogonal, even orthogonal plus, even orthogonal minus. For each row:

* `tails` gives dimension, family, field threshold \(Q_0\), number of block profiles, then upper estimates for ordinary non-subspace classes, exceptional non-subspace classes, fixed lines with refinements, moving spaces and total. Estimates are rounded upward in millionths, with the final rounding applied separately. A row certifies **all** prime powers \(q\ge Q_0\) in that family.
* `local` gives dimension, family, smaller field size, number of odd nondefining primes, number of unordered pairs, number requiring a witness before grid lookup, and the ceiling in millionths of the uniform local estimate. A large last entry can coexist with good estimates on some individual pairs.
* `targets` gives the remaining \((n,\text{family},q,r,s)\) after accounting for earlier certificates. Each one must occur in `matrix_cert.jsonl` and pass its independent replay from the stored matrices.

The special thresholds are as follows. All other rows below dimension 48 use 3. Even dimensions from 48 use 2. Odd dimensions always use at least 3.

| Dimension | Family and threshold |
|---:|---|
| 8 | S 23 |
| 9 | B 19 |
| 10 | S 32, both orthogonal signs 29 |
| 11 | B 32 |
| 12 | S 4, plus 5, minus 128 |
| 13 | B 5 |
| 14 | S 5, both orthogonal signs 4 |
| 15 | B 5 |
| 16 | minus 11 |
| 20 | minus 4 |

There are 6,699 block profiles in the 174 rows. The largest certified upper bound rounded to millionths is \(873300/10^6\) for plus type in dimension 10 starting at \(q=29\). Below the thresholds, the binary lookup uses 15,029 pairs, including 72 newly checked in dimension 14. There are 9,958 further unordered pairs over 133 group models with \(q\ge3\). Of these 9,474 pass the local inequalities, 48 have earlier grid certificates, and 436 have new matrix certificates. These counts describe coverage and overlap the stored witness counts.

## 2. Non-subspace estimates

For a prime \(r\), write \(D_r(M)=[G:M] f_M(P_r)^2\) for a class representative. For any set of classes the mixed contribution is at most
\[
 \sqrt{(\sum_M D_r(M))(\sum_M D_s(M))}
\]
by Cauchy–Schwarz. This permits a class count depending on the prime, since a class containing no full Sylow has zero term. Use [Burness I, Theorem 1 and Table 1](https://seis.bristol.ac.uk/~tb13602/docs/fpr1.pdf) with exponent \(\alpha=1/2-1/n\) on the centralizer-to-order ratio for ordinary classes. The only possible losses here are as follows, using [Burness III, Tables 2.1 and 3.1](https://seis.bristol.ac.uk/~tb13602/docs/fpr3.pdf).

* For symplectic groups use \(\alpha=1/2-2/n\) on stabilizers of a decomposition into two equal nondegenerate spaces and on symplectic extension fields of degree two. Both need \(4\mid n\).
* For even orthogonal groups use \(\alpha=1/2-1/n-1/(n-2)\) for the types \(\mathrm{GL}^{\pm}_{n/2}(q)\). The split type requires the plus group and the unitary type requires sign \((-1)^{n/2}\). Thus none occur in minus type when \(4\mid n\). In dimension 10 only one type can occur for each sign.
* None are needed in odd orthogonal dimension at least 9. The separate small entries for \(\mathrm{Sp}_8(2)\) and \(\Omega^-_{10}(2)\) do not enter these calculations, since those groups use existing certificates.

Each structure above gives at most one full isometry group class. For decompositions this follows by isometries on the summands, including the paired dual decomposition in the split linear case. For field structures identify the extension fields and take an isometry of the extension forms, which induce the prescribed forms by trace for symplectic groups and by the Hermitian norm for orthogonal groups. A nonzero trace functional can be absorbed by rescaling the extension form. Passing to the special or derived group splits a class into at most four. Thus a bound of 16 suffices, or 4 for dimension 10. The ordinary estimate is allowed to count all classes and we add the exceptional estimate separately.

For \(32\le n\le95\) use \(6n^5+nq\) classes by [the maximal-class proof](class_count.md). Below 32 use the individual estimates there. With \(\tau\) the divisor count, our upper bound is
\[
 8\left(q+1+\lceil3n/2\rceil+5\tau(n)+3\lceil\log_2 n\rceil+8
   +2n^3+36n^2(\lfloor\sqrt n\rfloor+1)+1988+15n+35\right)+n.
\]
The geometric terms retain \(\tau(n)\). Next come the alternating and sporadic terms, then cross-characteristic groups. The combined allowance \(35\sigma+n\) covers both the single-digit and twisted tensor families by [the tensor lemma](tensor.md) and [the degree count](class_count.md). For the general bound take \(\sigma\le8\), and for individual symplectic checks use \(\sigma\le2\).

For a profile \((k,\epsilon,t,a)\) as in §2 of the large-rank proof, put \(L=n(n+\sigma_0)/2\), where \(\sigma_0=1\) in symplectic groups and \(-1\) otherwise. The necessary condition for the split sign is odd \(k\). The code permits both signs in that case, even when one may supply no prime for a particular field. Let
\[
 J(u)=q^{u(u+\sigma_0)/2}
 \begin{cases}
 1&u=0\text{ or symplectic},\\
 2&\text{odd orthogonal dimension }u,\\
 2(1+q^{-u/2})&\text{positive even orthogonal dimension }u .
 \end{cases}
\]
Since \(r\equiv1\bmod 2k\), (4) and the centralizer estimates in the large-rank note yield
\[
 Y\le J(a)t!\left(\frac{2k(q^k+{\bf1}_{\epsilon=-1})}{2k+1}\right)^t,\quad
 X\le J(n-2ki) q^{ki^2}(1+{\bf1}_{\epsilon=-1})\quad(1\le i\le t).
\]
Here \(X\) bounds the centralizer of an element chosen using \(i\) identical blocks. The code chooses the best displayed value at \(Q_0\). Use \(|G|\ge q^L/8\) and sum \(Y(X/|G|)^\alpha\) over the allotted classes. All decreasing correction factors may be frozen at \(Q_0\), and the ordinary class count grows by at most \(q/Q_0\). The assertion on `dy+exp*dx+drift` checks that the resulting net power of \(q\) is nonpositive **for the choice made at the threshold**. This justifies the infinite field range. `power_upper` compares positive integer powers after clearing denominators, with a short circuit using integer bit lengths for very small values.

### Dimension 12, minus type, \(q\ge128\)

Only \(k=3\) needs a different argument. Then \(t=1,a=6\). The fixed space has sign \(-\epsilon\), so the product of the two order corrections is \((1+\epsilon q^{-3})(1-\epsilon q^{-3})\le1\). Both the centralizer and normalizer contain the full isometry group on the fixed space before restriction, so passing to the derived group divides by at least two. Thus \(X\le q^{18}\), \(Y\le6q^{18}/r\le q^{18}\), giving \(D_r(M)\le 3q^{-2}\) for ordinary classes. There are no exceptional classes. Use the count above omitting alternating and sporadic socles.

For those omitted types we use the stronger small-order estimate \(D_r(M)\le |M|Y^2/|G|\) from (1) of the large-rank note. Here \(|M|\le2\cdot10^{54}\). For sporadics this follows from the ATLAS orders and outer automorphisms, the Monster being largest. For an alternating socle of degree \(j\) use disjoint cycles of length \(\ell=3\) if the characteristic differs from 3, otherwise \(\ell=5\). Their elementary abelian subgroup lifts isomorphically to an odd-order subgroup through the scalar 2-kernel by taking a Sylow in its inverse image. Its rank is at most six, since nontrivial characters in a faithful orthogonal 12-space occur in inverse pairs. Thus \(j\le34\), and even allowing the exceptional outer automorphisms at \(j=6\) the required order bound follows. The numerical charge is \(8\cdot2\cdot10^{54} q^{-30}\) per class. Function `d12minus` combines these estimates, with the same linear growth allowance on the count.

## 3. Subspace estimates and small fields

For (8) of the large-rank proof, `moving` uses the actual possible fixed dimensions and the following tighter counts. Write \(A(a,j)\) for (7), replacing the constant 4 by 2 if \(q\ge3\), by 1 for \(j=0,a\), and the count by zero for impossible dimensions. The constant 2 follows from \(\prod_{i\ge1}(1-q^{-i})\ge1-\sum_{i\ge1}q^{-i}\ge1/2\) for \(q\ge3\).

* For nondegenerate \(d\)-spaces the moving count is at most \(\sum_{l\ge1}\binom tl A(a,d-2kl)\). A paired block must be taken in full or omitted.
* For singular spaces the count is zero for a negative block profile. For positive blocks it is at most \(\sum_{l\ge1}\binom tl 2^l A(a,d-kl)\), since one can use at most one half of each block.
* In the mixed trivial-action term \(2nA_d\), replace \(n\) by the maximum number of eligible irreducible constituents of dimension \(d\). This is \(2t\) for positive blocks with \(d=k\) and singular spaces, or \(t\) for negative blocks with \(d=2k\) and nondegenerate spaces, and zero otherwise. Each maximum may use a different profile.

For singular orbits the proof of (6) gives constant \(1/4\) in place of \(1/32\). After division by the orbit bound, every term is nonincreasing in \(q\), as checked by the exponent assertions in `spaces`. Lines and refinements use §5 of the large-rank proof with the largest fixed dimension, rounding half exponents against us. In the binary rows \(n\ge48\), the same three-frame estimate applies because \(u\ge24\) in the fixed-half case and \(2^{2-u/2}+2^{5-u}<1/1000\). In other binary orthogonal cases use the line estimate with \(a+c\le n-2\). Thus \(3/4\) is sufficient.

For fields \(3\le q<Q_0\) use `small_profiles.py` to factor \(q^k-\epsilon\) exactly, verify the full list against the odd nondefining part of the group order, and compute the actual Sylow orders. Replace \(J\) by the exact fixed-space isometry order and the moving centralizer factor by
\[
 q^{ki(i-1)/2}\prod_{j=1}^i(q^{kj}-\epsilon^j).
\]
If the fixed space has dimension at least three, its full isometry group maps onto the full-group quotient by the derived orthogonal group. In odd characteristic reflections on the fixed space realize both square classes of norms, giving determinant and spinor norm, and in even characteristic a symmetry has nontrivial Dickson invariant. Thus the factor divided out is 4 or 2 respectively. We also divide by the scalar center of the special or derived group, since scalar multiplication of an odd-order lift by \(-1\) cannot give a conjugate. The exact normalizer estimate uses the same index correction and divides by the full Sylow order. In dimension 16 minus type we omit alternating and sporadic socles for \((q,r)=(3,41),(4,257)\). An alternating degree would have to be at least \(r\) and the script verifies \(r!/2\nmid |G|\). No sporadic order has factor 257 and only the Monster has factor 41, with 71 absent from the ambient order. These use the ATLAS order and outer automorphism tables, also see [the sporadic prime graphs and Tables 1–2](https://arxiv.org/pdf/2310.10113). This exclusion is made separately for each diagonal before Cauchy–Schwarz.

The function `cases` accepts an individual pair by inequalities only if the subspace charge is less than one and the product of the two diagonal non-subspace charges is strictly less than the square of the gap. Failure of that sufficient test is passed on for a witness.

## 4. Witnesses left by the bounds

**Binary dimension 14.** `rank7_binary.py` constructs the odd-order matrices and prescribed quadratic form from the [binary note](large_search.md), then uses permutations of the nonzero singular vectors. It computes a subgroup order lower bound by the sampled Schreier method in `explore.py`, requiring equality with
\[
 2^{42}(2^7-\eta)\prod_{i=1}^6 (2^{2i}-1)
\]
for sign \(\eta\). It covers 36 pairs per sign, 16 diagonal pairs overall. No primitive divisor theorem is needed for these 72 cases.

**The 436 stored matrix pairs.** The file `matrix_cert.jsonl` has rows
\[
 [n,\text{family},q,r,s,A,B,w,\ell,d,\text{attempt}].
\]
The verifier reads \(A,B\) directly. The last entry is diagnostic. The field is given by `models.Field` using base-\(p\) coordinates in its polynomial basis. The code verifies both prime orders and preservation of the alternating form or the required quadratic form. In the minus case the last plane has quadratic form \(x^2+xy+c y^2\) with no nonzero zero, checked by testing all possible ratios. Orthogonal generators of odd order belong to the derived group.

Set \(H=\langle A,B\rangle\), \(q=p^f\). The checks show that \(Y=w(A,B)^d\) has prime order \(\ell>17\), with \(\operatorname{ord}_\ell(p)=8f\), so \(\operatorname{ord}_\ell(q)=8>n/2\) in every tested case. In particular \(U=\operatorname{im}(Y-I)\) is the unique nontrivial irreducible summand for \(Y\), of dimension eight. It is orthogonal to the fixed space, and the two are complementary by semisimplicity. The code checks that the \(H\)-span of a nonzero column of \(Y-I\) has dimension \(n\). An \(H\)-invariant subspace would either contain \(U\) or lie in the fixed space, in which case its perpendicular contains \(U\). This proves irreducibility. It also checks that the simultaneous commuting algebra has dimension one by solving \(XA=AX,\ XB=BX\) over \(\mathbb F_q\).

Now use [Guralnick–Malle, Theorem 2.2 and Table 1](https://arxiv.org/pdf/1005.3756).

1. There is no Table 1 entry with \(e=8\) in these dimensions. A proper subfield normalizer cannot contain \(Y\). Its scalars have order dividing \(q-1\), and for field size \(p^a\) with \(a\mid f,\ a<f\) one has \(an\le6f<8f\).
2. An extension field degree divides \(\gcd(n,8)\). Its automorphism group is a 2-group, so both odd-order generators act linearly over the extension, contradicting the commuting algebra check.
3. In the classical alternative the special linear group is too large. For a square field, a natural special unitary group preserves no nonzero bilinear form over the scalar field. Indeed, in an orthonormal basis, take a norm-one scalar \(\lambda\) of order \(\sqrt q+1\ge3\) in coordinate \(i\), its inverse in a spare coordinate, and identity elsewhere. Invariance forces the \(ii\) entry to vanish since \(\lambda^2\ne1\). For \(i\ne j\), taking the spare coordinate outside \(\{i,j\}\) forces the \(ij\) entry to vanish as well. This contradicts the preserved nondegenerate polar form. In orthogonal cases a competing symplectic group is too large. In even dimension the two derived orthogonal orders have ratio strictly between one and two, so neither can be properly contained in the other. This leaves the required derived group in the orthogonal cases.
4. For the symplectic target in odd characteristic, a natural derived orthogonal group cannot preserve a nonzero alternating form by absolute irreducibility and uniqueness of its symmetric form. In even characteristic, if \(H\) contains a derived orthogonal group in the natural representation, the polar form is proportional to the given symplectic form by absolute irreducibility. In this case containment of the derived group in a proper subgroup forces preservation of its quadratic refinement, by the transvection argument in [the classical note, §4.3](other_classical.md). The verifier rules this out: all refinements are \(Q_0(x)+\sum c_i x_i^2\), and testing the basis columns of both matrices gives an inconsistent linear system for \(c_i\). Thus \(H\) is the entire symplectic group.

This proves generation before the central quotient, so the images can be enlarged to the required Sylows. The argument is conditional on the cited subgroup classification and standard classical group structure. The replay alone checks the matrix hypotheses. It needs no statistical assumption about the discovery procedure.
