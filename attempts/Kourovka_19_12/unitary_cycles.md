# Unitary homologies by permuting one cyclic summand

**Round 5, effective paper argument.** Let \(n\ge3\), \(\Omega=\{z:z^{q+1}=1\}\), and suppose a projective target has a lift
\[
                 c\,{\rm diag}(\beta,1,\ldots,1)\in SU_n(q),
                   \qquad 1\ne\beta=c^{-n}.
\]
If the order of \(\beta\) is a power of a prime \(p\) **not dividing \(n\)**, the conjectured inequality holds for this target. This includes every projective homology when \(q+1\) is prime. For that case \(q+1\mid n\) rules out any \(\beta\ne1\). In particular this covers the binary field in **every dimension**. It also covers every target of this type when \(q+1\) is a prime power and \(n\) is prime to \(q+1\). No large-parameter limit is needed.

We will work over the coefficient field \(\mathbb F_p\) in a counting argument. This \(p\) divides \(q+1\) and is unrelated to the characteristic of the unitary matrices. We use only the constructive rank-one lemma in [UC §6](unitary_cyclic.md), unitary conjugacy and the weighted projection in [UG §5](unitary_growth.md). In particular the proof does not require UC (1) or any character estimates.

### A permutation of occupancies

Let \(L=p^k\). On vectors of \(L\) nonnegative integer counts summing to \(m\), allow a step which moves **one** item from one position to the next cyclically. If \(p\nmid m\), there is a permutation of these vectors using only allowed steps.

To prove this, first distinguish the \(m\) items and use the vector space over \(\mathbb F_p\) with basis the words of length \(m\) in \(\mathbb Z/L\). Let \(D_i\) advance coordinate \(i\) by one. They commute and \(D_i^L=I\), so
\[
                         \left(\sum_i D_i\right)^L=m I .
\]
This follows from the Frobenius identity for commuting matrices in characteristic \(p\). Send a word to the basis vector of its counts by a surjection \(B\). The sum of the shifts descends to the matrix \(A\) on count vectors which sends \(x\) to the sum of its allowed successors with coefficients \(x_i\) reduced modulo \(p\). Thus \(A B=B\sum_i D_i\). Choose a representative word for each vector, giving a right inverse of \(B\). We get \(A^L=mI\) and hence \(\det A\ne0\). A nonzero permutation term in this determinant is the required permutation. This argument only needs the implication that a nonzero entry gives a step. An allowed entry can vanish modulo \(p\).

[UnitaryCycles.lean](UnitaryCycles.lean) checks this matrix implication including the Frobenius power, descent, right inverse and determinant argument. The construction and interpretation of the matrices are given here.

### Splitting and scalar stabilizers

Use all full unitary labels temporarily, of every determinant. For a label \(X\) of dimension \(n\), let \(e\) be the gcd of \(q+1\) and its elementary exponents, and \(h\) the order of its scalar stabilizer in \(\Omega\). Every stabilizer lies in \(Z=\{a\in\Omega:a^n=1\}\) by determinants. We claim that the exact weight \(he/v\) of UG §5 simplifies to
\[
                                  w(X)=he .                            \tag{38}
\]
Indeed the splitting index is \(e\) by [Macdonald's formula recalled in Schaeffer Fry and Vinroot, §2.2](https://www.math.wm.edu/~vinroot/SURealClassesJGT_Revised.pdf#page=4). Each invariant factor is the \(e\)-th power of a monic polynomial fixed by the stabilizer. Its root polynomial has degree divisible by \(h\) by its nonzero constant. Thus \(he\mid n\). By the orthogonal block-shift construction in [UU §1](unitary_unipotent.md), an isometry inducing the scaling by \(z\) in that stabilizer has determinant
\[
                         z^{(n/h)\,h(h-1)/2}.
\]
Because \(e\mid n/h\), this belongs to \(\Omega^e\), the centralizer determinant subgroup. Thus the stabilizer acts trivially on the special classes and \(v=1\).

Resolve a label into layers indexed by individual \(z\in Z\) fixing it, with \(e\) copies per layer. This gives exactly (38). We will permute each layer, multiplying the determinant by \(\beta\). Restriction to determinant one then bijects the two required lists with all their weights.

### Applying the occupancy permutation

Fix \(z\) and let \(H=\langle z\rangle\). In its layer the elementary divisors are constant in multiplicity along every \(H\)-orbit of unitary primes. For such an orbit \(\mathcal O\) and any exponent \(a\ge1\), group one block of each prime at that exponent into a single cyclic summand with polynomial
\[
                        R=\prod_{P\in\mathcal O}P^a .
\]
This uses coprime primaries on an orthogonal sum. The list of multiplicities of these summands is an unconstrained list of nonnegative integers subject to the total dimension \(n\). Unique factorization recovers every original multiplicity. Moving these summands among orbits of the same exponent preserves the gcd \(e\) as long as their total number at each exponent stays fixed.

For each possible summand degree \(d\le n\) prime to \(p\), choose \(\theta_d\) in the Sylow \(p\)-subgroup of \(\Omega\) with \(\theta_d^d=\beta\). This is possible since raising to \(d\) acts bijectively on that subgroup. Scaling roots by \(\theta_d\) permutes the summand types of degree \(d\), commuting with \(H\) and preserving \(a\). On each cycle the determinant of the summand is multiplied by \(\beta\) in one step. In particular each cycle has length a power of \(p\) greater than one. Consecutive summands have disjoint prime supports. In fact two intersecting \(H\)-orbits of primes would be identical, and then the polynomials at the same exponent would agree, contradicting the determinant change.

Partition labels by the total multiplicity in each of these cycles, leaving the multiplicities at degrees divisible by \(p\) fixed individually. At least one cycle has total multiplicity \(m\) prime to \(p\), because otherwise the whole dimension would be divisible by \(p\). Choose one such cycle as a function only of this partition data, for example the first in a fixed order. Apply the occupancy permutation to it and leave every other coordinate alone. This is a permutation of the whole layer, preserving \(e\), so carry the copy index along. Each step replaces exactly one cyclic summand by a coprime one of determinant ratio \(\beta\). UC §6 realizes this on that summand by a homology. Its extension by the identity has the required full class. The repeated 1-eigenspace makes that full class unsplit, and the projection of UG §5 gives the original inequality for every normal subset.

The condition \(p\nmid n\) guarantees a cycle of total multiplicity prime to \(p\). Merely knowing \(\beta\) has prime-power order need not imply this condition when \(p^2\mid q+1\). The proof makes no assertion in that extra range. The field bound of [the separate large-field argument](unitary_fields.md) does not require any condition on \(\beta\) other than the homology hypothesis.

