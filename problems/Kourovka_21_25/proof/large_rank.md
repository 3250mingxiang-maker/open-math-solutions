# A uniform bound in large natural dimension

**Claim.** In natural dimension \(n\ge96\), every pair of prime divisors works in the simple linear, unitary, symplectic and orthogonal groups, independently of the field. This argument is separate from the character calculation in [the type A note](type_A.md). The [numerical refinement](rank_bounds.md) lowers the cutoff for symplectic and orthogonal groups.

Use [Burness–Guralnick, Corollary 2 and Remark 1](https://arxiv.org/pdf/2204.04311) to take both primes odd and different from the defining characteristic. Write \(G\) for the simple group and \(I_n\) for the full linear or isometry group. Work on the natural module, taking lifts when necessary. Use the following parameters.

| Family | \(b\) | \(\sigma\) | Size \(Q\) of the scalar field |
|---|---:|---:|---:|
| Linear | 1 | 0 | \(q\) |
| Unitary | 1 | 0 | \(q^2\) |
| Symplectic | 2 | 1 | \(q\) |
| Orthogonal | 2 | −1 | \(q\) |

Odd orthogonal dimension is only needed for odd characteristic, by the isomorphism in even characteristic. Use \(I_0=1\). The standard orders give
\[
 |I_a|\le4q^{a(a+\sigma)/b},\qquad |G|\ge q^{(n^2-n)/b-3}.
\]
For example the even orthogonal order is \(2q^{a(a-1)/2}(1\mp q^{-a/2})\prod_{i=1}^{a/2-1}(1-q^{-2i})\). The index loss from full orthogonal to projective derived is at most 8. In type A the determinant and scalar losses are at most \((q+1)n\). For the product estimates one can use \(\prod_{i\ge1}(1-2^{-i})>1/4\) by taking the first two factors and the tail bound \(1-\sum_{i\ge3}2^{-i}\), and \(\prod_{i\text{ odd}}(1+2^{-i})<2\) by the exponential bound.

## 1. A bound independent of the order of the maximal subgroup

For a Sylow \(P\) and a maximal subgroup \(M\), let \(f_M(P)\) be the probability that a uniformly random conjugate of \(P\) lies in \(M\). Put \(Y_P=|N_G(P)|/|P|\). If any full Sylow occurs in \(M\), all such Sylows are \(M\)-conjugate, so their number is at most \(|M|/|P|\). Consequently
\[
 [G:M] f_M(P)\le Y_P.                                            \tag{1}
\]
For a prime order element \(x\) conjugate into \(P\), we also have \(f_M(P)\le\mathrm{fpr}(x,G/M)\). For a **non-subspace** maximal subgroup, [Burness, Definitions 1–2, Theorem 1 and Table 1](https://seis.bristol.ac.uk/~tb13602/docs/fpr1.pdf) gives
\[
 f_M(P)<(|C_G(x)|/|G|)^{1/2-\delta},\qquad
 \delta\le 2/(n-2).
\]
Here the dimension in that theorem is the natural dimension in the range in use. The action is faithful by simplicity. Multiplying by (1) gives
\[
 [G:M] f_M(P)^2\le Y_P(|C_G(x)|/|G|)^{1/2-\delta}.                 \tag{2}
\]
For independent conjugates of \(P,R\) the probability of lying in a common conjugate of \(M\) is at most \([G:M]f_M(P)f_M(R)\), bounded by the geometric mean of (2) on the two sides. This is where the normalizer and element estimates serve different purposes. By [the maximal-class bound](class_count.md), at most \(3n^6q\) classes need be summed.

## 2. Blocks of an odd Sylow subgroup

Fix an odd prime \(r\nmid q\) dividing \(|G|\). The following are the elementary torus blocks. Let \(k=\operatorname{ord}_r(q)\) in the linear case, \(k=\operatorname{ord}_r(-q)\) in the unitary case, and \(k=\operatorname{ord}_r(q^2)\) otherwise. Each block has dimension \(bk\). Let \(L=q^k-\epsilon\) where the sign is as follows.

* In the linear group use \(\epsilon=1\), a field multiplier on \(\mathbb F_{q^k}\).
* In the unitary group take \(\epsilon=(-1)^k\). For odd \(k\) use norm-one multipliers on \(\mathbb F_{q^{2k}}\) with Hermitian form obtained by tracing \(v w^{q^k}\) to \(\mathbb F_{q^2}\). For even \(k\) pair a multiplier on a \(k/2\)-space over \(\mathbb F_{q^2}\) with its Hermitian contragredient.
* For symplectic and orthogonal groups, \(\epsilon=1\) if \(\operatorname{ord}_r(q)=k\) is odd. Use a multiplier on a \(k\)-space and its dual inverse. Otherwise \(\operatorname{ord}_r(q)=2k\), \(\epsilon=-1\), and use norm-one multipliers on \(\mathbb F_{q^{2k}}\) over \(\mathbb F_{q^k}\). In the orthogonal case take the trace of the norm, and in the symplectic case take the trace to the base field of \(\eta v w^{q^k}\) with \(\eta^{q^k}=-\eta\ne0\). The orthogonal block has sign \(\epsilon\). For the negative block the number of zero vectors, including zero, is \(1+(q^{k-1}-1)(q^k+1)\) by norm fibers, giving minus type.

Take \(t=\lfloor n/(bk)\rfloor\), except that in even orthogonal dimension \(n=2m\), if \(kt=m\) and \(\epsilon^t\) is the wrong sign, subtract one. Put \(a=n-bkt\). Then
\[
 t\ge1,\qquad a\le bk,\qquad a\le n/(t+1)\le n/2.                \tag{3}
\]
The first inequality follows from the order formulas. For even orthogonal groups the last order factor \(q^m-\epsilon_G\) contributes exactly when \(k\mid m\) and the signs match, in addition to the factors \(q^{2i}-1\) for \(1\le i<m\). When there is a positive even-dimensional orthogonal remainder its type can always be chosen to give the specified total type. The half-dimension inequality is strict outside the even orthogonal exception.

Let \(B\) consist of independent cyclic multipliers of order \(L_r\), the \(r\)-part of \(L\), on the \(t\) blocks. Include also a Sylow \(r\)-group permuting the blocks. This gives a Sylow in the full group: the contributing factors at consecutive multiples of \(k\) have valuations \(v_r(L)+v_r(i)\) for \(1\le i\le t\), by lifting the exponent. For type A intersect with the determinant-one group, affecting the base only when \(k=1\), where we impose product one. In the other families all odd-order subgroups already lie in the required group before the scalar quotient. Passing to the simple quotient gives a Sylow \(P\). Denote the resulting base *before* the scalar quotient by \(B_0\), and its subgroup killed by \(r\) by \(E\).

The base \(B_0\) is characteristic in the lifted Sylow. If an abelian normal subgroup contained an element permuting blocks by \(\pi\ne1\), it would contain every commutator with an element of the base, and these would have to commute with that element. On \(E\) this says \((\pi-1)^2=0\). A coordinate vector on a moved cycle contradicts this, since the cycle has length at least three. Under the product-one restriction use the difference with a coordinate outside that cycle, or, for one cycle using all coordinates, a difference of adjacent coordinates. In the latter case \((\pi-1)^3\) on a coordinate has nonzero endpoints since \(n>3\). Thus every abelian normal subgroup lies in the base. The inverse image of \(P\) in the special or derived group is the lifted Sylow times the scalar kernel, with a unique Sylow \(r\)-subgroup. A lift of the normalizer therefore normalizes \(E\).

Over the algebraic closure, nontrivial weights on different blocks use distinct coordinate characters, even under the product-one restriction. On each block the weights form one orbit of length \(k\) under the signed field map \(q\) or \(-q\) in type A, or one orbit of length \(2k\) under field and inversion together in the other types. All occur once. Thus a normalizer permutes the \(t\) blocks, preserves the fixed \(a\)-space and has at most \(bk\) possible induced actions on the weights of each block once its destination is specified. On a single block the commuting isometries have order \(L\). For \(i\) identical blocks with the **same** multiplier the commuting group on their sum is \(\mathrm{GL}_i(q^k)\) for \(\epsilon=1\) and \(\mathrm{GU}_i(q^k)\) for \(\epsilon=-1\). Indeed an intertwiner is linear over the field generated on the irreducible constituent. On paired constituents the second action is forced by duality, and in the norm case the isometry condition is Hermitian over the extension, by nondegeneracy of the trace pairing. For even characteristic orthogonal groups the quadratic condition can only reduce the polar isometry centralizer. We obtain
\[
 Y_P\le |I_a|(bkL)^t t! / |\widehat P|,                          \tag{4}
\]
where \(\widehat P\) is the lifted Sylow. The ratio is unchanged on passing to the quotient if one divides both lifted normalizer and lifted Sylow by the same \(r\)-part of the center, and any additional central kernel in the normalizer only decreases it. For an element \(x\) of prime order in the quotient obtained from a lift of order \(r\), the projective centralizer has order at most the full centralizer of the lift. Indeed the possible scalar factors in projective commutation number at most the order of the scalar kernel, which is divided out.

## 3. Estimating (2)

The following convenient estimates lose some sharpness:
\[
 \log_q Y_P\le (n^2/4+2n)/b+2,\qquad
 \log_q|C_G(x)|\le(n^2/3+n)/b+5.                                \tag{5}
\]
For the first, discard the denominator in (4) and use \(L\le2q^k,\ t!\le t^t\). The logarithm is at most \((a^2+n)/b+2+t\log_2(2n)\). For \(t=1\) use \(a\le n/2\). For \(t\ge2\) use \(a\le n/3,\ t\le n/b,\ \log_2(2n)\le n/10\) for \(n\ge96\).

For the second choose an order-\(r\) multiplier identically on all blocks if \(bk\ge3\). The centralizer is at most \(8q^{(a^2+\sigma a)/b+kt^2}\). For \(t=1\), \(a^2+(n-a)t+a\le n^2/4+n\). For \(t\ge2\),
\[
 a^2+(n-a)t\le \max\{nt,\ n^2/(t+1)^2+nt^2/(t+1)\}\le n^2/3.
\]
The first bound is convexity in \(a\) using (3). The second expression is convex in \(t\) on \([2,n/3]\) and satisfies the bound at both endpoints. If \(bk=2\) use only \(i\) blocks, with \(i\) a nearest integer to \(n/3\). This is feasible even with the sign correction. If \(bk=1\) use \(i\) copies each of a scalar of order \(r\) and its inverse, so the determinant is one. In both cases use \((n-2i)^2+2i^2\le n^2/3+3/2\) and the same full-group orders. The lift is nonscalar.

Since \(1/2-2/(n-2)\ge19/40\), (2) and (5) yield
\[
 \log_q([G:M]f_M(P)^2)
 \le (-n^2/15+59n/20)/b+6\le -n^2/(32b).
\]
The count \(3n^6 q\) for the maximal classes gives total probability at most \(3n^6 q^{1-n^2/64}<1/100\) in this range.

## 4. Common invariant spaces

Conjugate the two lifted Sylows independently by uniform elements of \(I_n\). Their images are independent uniform Sylows in \(G\), since the full group normalizes the special or derived group and the latter is transitive on its Sylows. Use only their subgroups \(E\) for the subspace estimates. By semisimplicity and the distinct weights, each invariant space is an arbitrary subspace of the fixed \(a\)-space plus a subset of the nontrivial irreducible constituents. Every such constituent has dimension at least \(bk/2\). A paired block has two mutually dual totally isotropic halves. An unpaired block is irreducible.

If there is a common invariant proper nonzero subspace, we may take one of dimension at most \(n/2\), using the perpendicular space or, in the linear case, also considering the dual action. Inside it choose a minimal nonzero common invariant space \(W\), of dimension \(d\). Either both groups act trivially, in which case there is a common fixed line, or at least one acts nontrivially. In the latter case if one acts trivially, \(W\) is irreducible for the other and hence is **one of at most \(n\) specified constituents**. In the isometry cases the radical of \(W\) is invariant, so \(W\) is nondegenerate or totally isotropic. In even characteristic orthogonal type, a space on which the polar form vanishes but the quadratic form does not has an invariant hyperplane of singular vectors. Minimality forces it to be a nonsingular line, fixed pointwise because squaring is injective, already covered by the common fixed lines.

Here and below take orbits under the full group. For the ordinary (linear or nondegenerate) spaces put \(h=0\), for totally singular or isotropic ones put \(h=1\). Every orbit has size at least
\[
 \tfrac1{32} Q^{d(n-d)-h d(d+1)/2}.                              \tag{6}
\]
For \(h=0\) this follows from the Gaussian coefficient or the quotient of isometry group orders for an orthogonal decomposition. For \(h=1\) use Witt transitivity and count singular flags. The successive numerator factors for \(i=0,\ldots,d-1\), divided by \(Q^{d-i}-1\), are
\[
 \begin{array}{c|c}
 \mathrm{Sp}_{2m},\,\mathrm O_{2m+1} & q^{2(m-i)}-1\\
 \mathrm O^\eta_{2m} & (q^{m-i}-\eta)(q^{m-i-1}+\eta)\\
 \mathrm U_n & (q^{n-2i}-(-1)^{n-2i})(q^{n-2i-1}-(-1)^{n-2i-1}).
 \end{array}
\]
These follow by taking a line in the successive perpendicular quotients and dividing out the flags in a \(d\)-space. For each row the product of normalized factors below one is at least \(1/4\) when the orbit exists, proving (6).

The number of admissible \(j\)-spaces in an \(a\)-dimensional fixed space is at most
\[
 4Q^{j(a-j)-h j(j-1)/2}.                                        \tag{7}
\]
Indeed choose a basis, imposing at least the previous independent orthogonality conditions when \(h=1\), then divide by \(|\mathrm{GL}_j(Q)|\). Denote the bound for \(j=d\) by \(A_d\), replacing \(a\) by \(n/2\), and let \(B_d\) bound the number of invariant \(d\)-spaces with nontrivial action of the given kind. For the two independent conjugations, the expected number of the relevant common spaces is at most
\[
 32(2n A_d+B_d^2) Q^{-d(n-d)+h d(d+1)/2}.                        \tag{8}
\]
This uses the smallest orbit lower bound for each possible match. The \(2n\) term uses minimality. The term with \(B_d^2\) may count many extra spaces.

For \(B_d\) a nonempty subset of constituents is used, so \(j\le d-bk/2\), \(a\le bk\), and \(j(a-j)\le j(2d-3j)\le d^2/3\). The subset count is at most \(\min((n+1)^d,2^n)\), by listing at most \(d\) indices in order and padding with zeros. Also \(j(a-j)\le n^2/16\), and \(j(a-j)-j(j-1)/2\le(n+1)^2/24\). Multiply the subset count by (7) with the better exponent. Here are details of the resulting slack.

* After dividing by the power in (6), the \(A_d\) exponent is at most \(-d(n/2-1)\).
* When \(d\le n/4\), the exponent saving for \(B_d^2\) is at least \(d(n-13d/6-1/2-2\log_2(n+1))\ge nd/4\), using \(2\log_2(n+1)\le n/6\).
* When \(n/4\le d\le n/2\), for \(h=0\) the saving is at least \(n^2/16-2n\). For \(h=1\) it is at least \(n^2/8-n/4-(n+1)^2/12-2n\), using concavity of the orbit exponent in \(d\). Both are at least \(n^2/64\).

Allowing both kinds, or both primal and dual in the linear case, the sum in (8) is at most \(1024n(n2^{1-n/2}+2^{-n/4})<1/100\).

## 5. Fixed lines and quadratic forms

Write \(a,c\) for the two fixed dimensions. In the linear or symplectic case the expected number of common fixed lines is
\[
 \frac{(Q^a-1)(Q^c-1)}{(Q-1)(Q^n-1)}\le Q^{a+c-n}/(Q-1).
\]
In the symplectic case \(a+c\le n-2\), so this costs at most \(1/4\). In even characteristic we must also exclude a common quadratic refinement of the symplectic form, by Burness's Definition 1. The refinements form an affine space under squares of linear functionals. A given \(E\) fixes at most \(q^a\) of them, since the dual fixed dimension is \(a\). The two full orbits have sizes \((q^n\pm q^{n/2})/2\) by the isometry group orders. Thus this extra cost is at most \(2q^{a+c-n}/(1-q^{-n/2})<0.51\).

For the orthogonal and unitary cases take the quadratic norm on the underlying base-field space of dimension \(D=n\) or \(2n\) respectively. The fixed subspaces have base dimensions \(A,C\), with nonsingular polar forms. For each value \(z\in\mathbb F_q\), nonzero vectors of that norm form one orbit by Witt extension if present. Their number in dimension \(u\) lies between \(q^{u-1}-q^{u/2}-1\) and \(q^{u-1}+q^{u/2}\). This follows by additive character orthogonality, since a nontrivial quadratic sum has absolute value \(q^{u/2}\) by squaring its absolute value and using the nondegenerate polar form. Counting nonzero common vectors by norm and dividing by \(Q-1\) gives the bound
\[
 \frac{(q^A+q^{1+A/2})(q^C+q^{1+C/2})}
 {(Q-1)q^D(1-q^{1-D/2}-q^{1-D})}.
\]
It increases with the two dimensions. Since \(A,C\le D/2\), this is below \(0.51\) for \(Q\ge3\). For binary orthogonal groups with \(a+c<n\) one has \(a+c\le n-2\) by parity, giving a bound below \(0.26\).

It remains to control binary orthogonal fixed halves \(a=c=n/2\) and the linear group over \(\mathbb F_2\) when \(n\) is odd and \(a=c=(n-1)/2\). In all other linear cases the two line estimates, including the dual, already sum to at most \(1/2\). For the two binary exceptions let \(z=2^w-1\), where \(w\) is the dimension of the intersection of the fixed spaces, and write \(T_j\) for its number of ordered independent \(j\)-frames. Then
\[
 {\bf1}_{w>0}\le T_1-T_2/3+T_3/21
 =z-z(z-1)/3+z(z-1)(z-3)/21.
\]
Indeed the right side minus one factors as \((z-1)(z-3)(z-7)/21\), and at zero the right side is zero.

For \(j=1,2,3\), in both cases we have
\[
 0.98\,2^{j(a+c-n)}\le\mathbb E T_j\le1.02\,2^{j(a+c-n)}.       \tag{9}
\]
For the linear group divide the product of frame counts in the fixed spaces by the ambient frame count, using \(\prod_{i<j}(2^u-2^i)\). For the orthogonal group partition the frames by the \(J=j(j+1)/2\) bits specifying the quadratic form on their span in the given basis. Witt extension gives a single orbit per specification. In each dimension \(u=a,c,n\) the count per specification is between \(2^{ju-J}(1-1/1000)^j\) and \(2^{ju-J}(1+1/1000)^j\). Indeed after choosing \(i<j\) vectors there are \(i\) independent polar equations and one quadratic equation. Additive character expansion gives \(2^{u-i-1}\) choices with error at most \(2^{u/2-1}\), because adding a linear form to the quadratic sum does not change its magnitude. Remove at most \(2^i\) dependent choices. The relative error is below \(1/1000\) for \(u\ge47\). Sum the product of the two counts divided by the ambient count over the \(2^J\) specifications to get (9).

The resulting binary orthogonal cost is at most \(1.02-0.98/3+1.02/21<0.75\). The binary linear cost including the dual is at most \(2(1.02/2-0.98/12+1.02/168)<0.88\). In every family the fixed-line and refinement costs, (8), and the non-subspace contribution sum to less than one. Every proper generated group would be contained in a maximal subgroup of one of the types just excluded. A generating pair therefore exists.
