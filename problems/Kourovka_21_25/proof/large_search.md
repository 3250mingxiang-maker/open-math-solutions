# Matrix certificates for the binary symplectic groups

The separate run `large_search.py` tests every unordered pair of odd prime divisors of \(\mathrm{Sp}_{2m}(2)\) with \(7\le m\le40\). The proof of generation for these certificates uses [Guralnick and Malle, *Products of conjugacy classes and fixed point spaces*, Theorem 2.2 and Table 1](https://arxiv.org/pdf/1005.3756). It avoids enumerating either the group or its natural permutation action. All matrix and polynomial operations in this run are exact over \(\mathbb F_2\). This is a computer-assisted deduction with the indicated external theorem.

## 1. Certificate data

Each line of `large.jsonl` is an array
\[
 [m,r,k,s,h,\mathrm{seed},u,j,P,\mathrm{attempts}].
\]
Here \(r\le s\) are the primes, \(k=\operatorname{ord}_r(4),\ h=\operatorname{ord}_s(4)\), and \(P\) is encoded as the integer whose bit \(i\) is the coefficient of \(X^i\). The seed reconstructs a symplectic change of basis by Gram–Schmidt. The certificate uses the words \(A^i B\) for \(1\le i\le u\le8\). Word \(j\) supplies the large irreducible factor \(P\). The last entry is diagnostic. Verification needs only the successful seed.

The order of the group is \(2^{m^2}\prod_{i=1}^m(2^i-1)(2^i+1)\). Trial division in `audit.factor` of both factors for every \(i\) generates exactly the required prime list. The first contributing index is \(k\) or \(h\). The replay reconstructs the entire parameter list and checks the row count, order and parameters.

## 2. Matrices

Coordinates are in consecutive hyperbolic pairs, with form matrix \(J\) swapping the two coordinates of each pair. Matrices are stored as lists of columns, each a bit vector. The check `symplectic` multiplies \(J A^{\mathsf T}J A\) and requires the identity. Direct sums use disjoint coordinates.

For the first prime the code constructs a block of dimension \(2k\). If \(r\mid 2^k-1\) it takes an order-\(r\) multiplier on \(\mathbb F_{2^k}\) and its inverse transpose. Otherwise it uses a multiplier on \(\mathbb F_{2^{2k}}\), preserving the pairing \(\operatorname{Tr}_{2^{2k}/2}(x y^{2^k})\), and changes to a symplectic basis. In **both** branches it checks that the resulting matrix preserves \(J\), is nonidentity, and has \(r\)-th power identity. Those tests suffice independently of the construction. The block is repeated \(\lfloor m/k\rfloor\) times, except for \(r=3\), where \(\lfloor(2m+1)/3\rfloor\) copies give a more balanced spectrum. Unused coordinates are fixed. The second prime gets the same construction, then conjugation by a checked symplectic matrix. Thus \(A,B\) have the requested prime orders. Put \(H=\langle A,B\rangle\), \(n=2m\).

## 3. How the verifier proves generation

### Characteristic polynomial and primary dimensions

For each word \(Z=A^i B\), `charpoly` builds a filtration by invariant spaces. Modulo the space already built, follow a new vector and successive \(Z\)-images until the first dependence. Polynomial tags in binary Gaussian elimination recover the monic relation. The quotient generated at this step is cyclic and has that characteristic polynomial. Reset its tags to zero before the next quotient. Multiplication gives the full characteristic polynomial \(C\).

`profile` uses that \(X^{2^d}-X\) is the squarefree product of all monic irreducibles whose degrees divide \(d\). Remove smaller degrees first. The gcd at stage \(d\) then contains one copy of each remaining factor of degree \(d\). Repeated division and gcd count multiplicities. A drop in the degree of this gcd at depth \(b\) shows that some degree-\(d\) factor has multiplicity exactly \(b\), hence some primary space has dimension \(db\). The verifier accumulates the gcd of **all** these primary dimensions over the words. A residual polynomial of positive degree below twice the next possible irreducible degree is itself irreducible.

### Irreducibility and a large primitive divisor

At the indicated word the code requires an irreducible factor \(P\) of degree \(e>n/2\). It also checks irreducibility directly by gcd with \(X^{2^d}-X\) through degree \(\lfloor e/2\rfloor\). There is one copy of \(P\). The operator \((C/P)(Z)\) has image the irreducible \(e\)-dimensional primary space \(U\). Find a nonzero vector in this image and check by elimination that the span of its \(A,B\)-orbit is the whole natural space.

To see why this proves irreducibility, any \(H\)-invariant space is \(Z\)-invariant, hence splits according to the primary decomposition and either contains \(U\) or is contained in the complementary sum. The reciprocal polynomial of \(P\) is also a factor, because \(Z\) preserves a nondegenerate alternating form. Since \(2e>n\) it must equal \(P\). The complementary sum therefore equals \(U^\perp\), by orthogonality of primary components with nonreciprocal polynomials. In the second case the perpendicular of the invariant space contains \(U\). The orbit-span check rules out both possibilities for a nonzero proper invariant space.

For an additional check, [the independent arithmetic verifier](independent_audit.py) factors \(2^e-1\). Remove the whole prime powers belonging to primes \(\ell>2e+1\) with \(\operatorname{ord}_\ell(2)=e\), and call the remaining integer \(a\). It checks \(X^{2^e-1}=1,\ X^a\ne1\bmod P\). A root thus has order divisible by at least one such prime. In detail the first polynomial is squarefree after subtracting one, so some root survives the second test. That root has degree at least \(e\), also proving irreducibility. The word order is a multiple of the root order, so a power supplies the requisite element of prime order in Theorem 2.2. The test succeeds on all 55,356 distinct stored polynomials, with 73,447 uses. It strengthens the original composite-or-prime test in the seed replay.

[The second binary verifier](binary_full.py) decodes the same matrices and performs an independent set of matrix checks. The one-vector minimal polynomials on a spanning collection of cyclic spaces divide \(X^r-1\) or \(X^s-1\). A Krylov relation at the indicated word produces an explicit vector of annihilator \(P\), whose joint orbit spans. It calculates characteristic polynomials where needed by a similarity reduction to lower Hessenberg form and a last-row determinant recurrence. After the semilinear exclusion below, every rank of a sum of words must be divisible by the commuting field degree, as must \(e\) and \(n\). The verifier requires a gcd of one using these ranks. Its deterministic choices of sums affect only how quickly such a certificate is found. The Arf test and the inconsistency test use the full equations on both matrices.

### Extension fields, including nonlinear action

Suppose \(H\) preserves an extension field structure of degree \(f>1\) over \(\mathbb F_2\), allowing semilinear action. Its action on that field is cyclic of order dividing \(f\mid n\), generated by the images of \(A,B\). The only possible prime divisors of the image are \(b\in\{r,s\}\) dividing \(n\).

If the field action of a word has order divisible by \(b\), its characteristic polynomial belongs to \(\mathbb F_2[X^b]\). Indeed after scalar extension the \(f\) embeddings of the extension field give \(f\) summands, and the word permutes them in cycles of the length of its field action. On a cycle of length \(d\) the characteristic polynomial is \(\det(X^d I-L)\) for the return map \(L\). This proves the assertion without any semisimplicity assumption.

For each \(b\), write \(\alpha,\beta\) additively for the images of \(A,B\) in the \(b\)-part of the cyclic image. They have orders dividing \(b\). If the polynomial of \(A^iB\) is **not** in \(\mathbb F_2[X^b]\), then \(i\alpha+\beta=0\). When \(b\ne r\) this already gives \(\beta=0\) as \(\alpha=0\). When \(b\ne s\) and \(b\nmid i\) it gives \(\alpha=0\) as \(\beta=0\). Otherwise two such exponents distinct modulo \(b\) force both to vanish. The replay requires elimination of every candidate \(b\).

It follows that the whole extension field commutes with \(H\). Every primary space of every word must now be a vector space over that field, so \(f\) divides the accumulated gcd of the primary dimensions. The required gcd is one, excluding extension fields.

### Orthogonal and other overgroups

Every quadratic refinement of the fixed alternating form is \(Q_0(v)+\ell(v)\), where \(Q_0(v)=\sum_j v_{2j}v_{2j+1}\) in zero-based coordinates and \(\ell\) is a linear functional. For \(M=A,B\), preservation is equivalent to the equations
\[
 \ell((M-I)e_i)=Q_0(Me_i)
\]
on all basis vectors. The difference of the two quadratic forms is linear, so checking a basis suffices. `common_quadratic` uses elimination on the augmented equations and requires inconsistency. This excludes an invariant quadratic refinement.

We can now apply the cited Theorem 2.2. There is no smaller field than \(\mathbb F_2\), the extension case was excluded, and the exceptional table has natural dimension at most nine. Here \(n\ge14\). The full special linear group is too large, and the field size is not a square. The only proper classical possibility to consider is containment of a derived orthogonal group. As proved in [§4.3 of the classical-group note](other_classical.md), a proper subgroup of the symplectic group containing such a group preserves a quadratic refinement of the given form. This contradicts the elimination check. Thus \(H=\mathrm{Sp}_{2m}(2)\). Enlarge the two cyclic subgroups to Sylows.

The use of a classification theorem is essential to this particular verification. The numerical routines alone establish the hypotheses and exclusions described above. No error probability is used in accepting a pair.


## 4. Binary orthogonal groups of both signs

`orthogonal_search.py` adapts the certificate to \(\Omega_{2m}^\pm(2)\) for \(8\le m\le32\). In `orthogonal.jsonl` the extra field immediately after \(m\) is the required Arf invariant, zero for plus and one for minus. The prime list uses all earlier indices \(i<m\) and the additional factor \(2^m-1\) for plus or \(2^m+1\) for minus. Here the groups have trivial center.

Write \(Q_c(x)=Q_0(x)+c\cdot x\). Its Arf invariant is \(\sum_i c_{2i}c_{2i+1}=Q_0(c)\) modulo two. This follows either from the hyperbolic basis formula or by multiplying the two-coordinate signed sums \(\sum_x(-1)^{Q_c(x)}\). For a basic fixed-point-free block the invariance equations of §3 have a unique solution. The program obtains it by binary elimination. When using up the entire dimension would give the wrong sign, one copy is omitted. The unused coordinates can then contribute either sign using the last hyperbolic pair. Both signs, the number of copies and all form equations are checked. The generators are nontrivial of odd prime order in the full orthogonal group, hence belong to its derived subgroup \(\Omega\) of index two.

For clarity, suppose \(A\) preserves \(Q_a\) and an unconjugated second generator \(D\) preserves \(Q_d\) of the same sign. Compute a random symplectic \(R\) and the unique vector \(v\) such that
\[
 Q_a(Rx)=Q_d(x)+F(x,v).
\]
The same Arf invariant forces \(Q_d(v)=0\), since the right side equals \(Q_d(x+v)+Q_d(v)\). The code checks this condition and sets \(P=R T_v\) with \(T_v x=x+F(x,v)v\). Then \(Q_a(Px)=Q_d(x)\). It checks the symplectic identity and both form equations directly. Thus \(B=PDP^{-1}\) preserves \(Q_a\).

The same word checks as in §3 prove irreducibility, the large primitive divisor condition and exclusion of extension subgroups. The invariant-form inconsistency test is replaced by the checks of the prescribed common form. In the classical alternative of Theorem 2.2 the symplectic and special linear groups are too large, and a special unitary group over the square root of the field size cannot occur. The two orthogonal derived group orders differ by a ratio \((2^m+1)/(2^m-1)\) strictly between one and two. By Lagrange's theorem an inclusion of one in the other is impossible. Thus the subgroup contains a derived orthogonal group of the requested order, giving equality. This verifies generation within each of the two orthogonal groups.
