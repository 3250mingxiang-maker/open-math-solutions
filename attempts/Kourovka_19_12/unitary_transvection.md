# Projective special unitary groups, every transvection target

**Claim.** For \(n\ge3\) and every prime power \(q\), except \((n,q)=(3,2)\), multiplication by a projective transvection class in \(\mathrm{PSU}_n(q)\) has a permutation certificate. No bound on \(n\) in terms of \(q\) is used.

Write \(k=\mathbb F_{q^2}\), let a bar denote its nonidentity involution, and use a Hermitian form linear in the first variable. The full isometry group is denoted by \(U\), its determinant-one subgroup by \(S\), and the norm-one subgroup of \(k^\times\) by \(\Omega\). Fix \(0\ne c\in k\) with \(\bar c=-c\). The transvections
\[
                     t_v(z)=z+c(z,v)v,\qquad (v,v)=0,\quad v\ne0
\]
form a single \(S\)-class, including inverses. Indeed scaling \(v\) realizes any nonzero trace-zero coefficient by the norm map. Use Witt's lemma for transitivity and an orthogonal complementary line to the hyperbolic plane through \(v\) for the determinant adjustment. Thus the ordinary relation \(X\to Y\) defined by \(Y\subseteq XC\) is symmetric for this target \(C\).

## 1. Full unitary classes and special unitary classes

We give details about the passage between classes, since equality of Jordan forms alone need not give special-unitary conjugacy. Use the usual unitary elementary divisors, as in [Schaeffer Fry and Vinroot, §§2–3](https://www.math.wm.edu/~vinroot/SURealClassesJGT_Revised.pdf). The basic facts used below can also be seen as follows.

* Matrices of \(U\) with the same geometric Jordan form are conjugate in \(U\). Apply Lang–Steinberg with the unitary Frobenius to the geometric centralizer in \(\mathrm{GL}_n\), which is connected as the invertible locus in a linear space. A monic polynomial with nonzero constant stable under the operation on roots \(\alpha\mapsto\alpha^{-q}\) will be called self-dual. The primary components are paired by this operation, by adjointness. A pair of distinct dual irreducibles consists of two totally isotropic dual modules. For an irreducible which is itself self-dual, the degree \(d\) over \(k\) is odd. Indeed the square of this operation, \(q^2\)-power Frobenius, acts transitively on its roots, so the operation is an odd cycle there.
* In a self-dual primary space write \(x=\theta u\) for its semisimple and unipotent parts. The action of \(\theta\) makes this an \(E=\mathbb F_{q^{2d}}\)-space. Adjointness extends the bar to \(a^*=a^{q^d}\) on \(E\), since \(\theta^*=\theta^{-1}\). The form is \(\operatorname{Tr}_{E/k} H\) for an \(E\)-Hermitian form \(H\) preserved by \(u\). Namely define \(H(z,w)\) by \((a z,w)=\operatorname{Tr}_{E/k}(aH(z,w))\) for every \(a\in E\), using nondegeneracy of the trace pairing. The adjoint identity gives the asserted properties. Write \(E_0=\mathbb F_{q^d}\).
* For a semisimple matrix the determinant of its full unitary centralizer surjects onto \(\Omega\). On a self-dual summand choose one nondegenerate \(E\)-line and scale by any norm-one element for \(E/E_0\). Its determinant over \(k\) maps onto \(\Omega\), since
\[
            \frac{q^{2d}-1}{q^2-1}=\frac{q^d+1}{q+1}\frac{q^d-1}{q-1},
           \qquad \gcd\left(q+1,\frac{q^d-1}{q-1}\right)=1
\]
for odd \(d\). On dual summands, scale a simple summand and use the inverse adjoint on its dual. The determinant is \(a/\bar a\) for arbitrary \(a\in k^\times\) by the finite-field norm. In particular semisimple projective classes are determined by the characteristic polynomial up to central scaling.

Group the projective vertices by full unitary conjugacy up to central scaling. Each such fiber is a transitive set of the abelian group \(U/S\) because conjugation by \(S\) is trivial on the vertices. If one arrow stays inside a fiber, a permutation of that entire fiber is possible. Indeed take a group element carrying its tail to its head. By abelianness that translation works at every vertex, since the multiplier class is preserved by \(U\). In particular, for such a fiber of size two we have either both loops or a swap. An arrow from a singleton fiber to any vertex in a second fiber gives arrows to every vertex in it.

## 2. An internal arrow in nonsemisimple fibers

We will also use one internal arrow for any fiber having a pair of distinct dual irreducibles, whether semisimple or not. Choose any nonzero \(v\) in the first of the totally isotropic dual modules. Right multiplication by \(t_v\) changes only an off-diagonal block between modules with disjoint spectra. This can be removed by a shear (the corresponding Sylvester map is invertible). Thus the Jordan form is unchanged.

For a self-dual primary component, decompose its \(E\)-unipotent \(u\) orthogonally into individual Jordan chains. To see existence, let \(N=u-1\) have largest length \(e\). Choose \(z\) with \(H(N^{e-1}z,z)\ne0\), possible since a sesquilinear form zero on the diagonal is zero by polarization using scalars with nontrivial involution. The chain is nondegenerate by the anti-triangular Gram matrix, using \(N^*=u^{-1}-1\). Continue on the perpendicular complement.

Suppose \(e\ge2\) and use such a chain with basis \(w=N^{e-1}z,\ldots,Nz,z\). Choose \(v=\gamma w\), \(\gamma\in E^\times\), isotropic. The only changed block of \(x t_v\) is the top-right one, between the last and first \(E\)-lines. The diagonal acts by \(\theta\) throughout and the first superdiagonal originally by \(\theta\). The added \(k\)-linear map there takes \(a\in E\) to
\[
          \theta c\gamma\operatorname{Tr}_{E/k}\big(a\gamma^* H(z,w)\big).
\]
Every \(k\)-linear map on \(E\) has unique expansion \(\sum_{i<d}a_i t^{q^{2i}}\) on input \(t\), by the root bound and dimension. All terms except the first are commutators with multiplication by \(\theta\), since \(\theta^{q^{2i}}\ne\theta\) for \(0<i<d\). A top-right shear therefore removes them without affecting other blocks. Only multiplication by \(\theta c\gamma\gamma^* H(z,w)\) remains of the addition. For \(e\ge3\) the first superdiagonal is untouched and the resulting \(E\)-linear block still has a single chain over \(E\). For \(e=2\) the same holds provided \(1+c\gamma\gamma^*H(z,w)\ne0\). At most one nonzero norm is forbidden. Thus we have an internal arrow except possibly when \(e=2,\ q=2,\ d=1\). All Jordan-form comparisons here are in the full group by §1, with the abelian translation addressing any splitting.

### The binary field

For \(q=2\) first set aside all fibers with a pair of distinct dual irreducibles or any chain of length at least three, and all with a nontrivial chain at a self-dual degree \(d>1\). They have internal permutations by the preceding argument. We will need some of these fibers later for partners, specifically only those with a single size-two chain over a self-dual field of degree \(d>1\) and all other chains of size one. Keep them available until §3.

In the remaining fibers suppose at least one eigenvalue in \(\Omega\) has multiplicity \(m\ge2\). There are three rational norm-one labels. At each such label the only data beyond multiplicity is the number \(l\) of length-two chains. A size-one chain here already gives full centralizer determinant. A size-two chain gives its squares by scalar multiplication on that nondegenerate plane, also all of \(\Omega\) since \(|\Omega|=3\). Thus these are singleton fibers.

* If any \(l\ge2\), use a loop. On the sum of two such chains, \(u=1+N\), \(N^2=0\). In hyperbolic coordinates with \(\operatorname{im}N\) first, the nonzero block of \(N\) is an invertible Hermitian matrix \(A\) (in characteristic two). Choose a nonzero vector \(w\) with \(w^\dagger A^{-1}w=0\), possible in dimension two over the finite field, where \(\dagger\) denotes conjugate transpose. The transvection adds \(ww^\dagger\) to this block, since \(c=1\). The determinant lemma keeps it invertible, leaving the Jordan form unchanged.
* Otherwise every \(l\) at a repeated label is 0 or 1, and can be toggled in either direction. On a two-dimensional scalar space use a transvection, which is an involution. Freeze all multiplicities and the nonrational data up to central scaling. If there is no residual symmetry choose one repeated label and toggle it. The only possible nontrivial residual symmetry cyclically permutes the three labels, in which case all three are repeated. The binary triples modulo rotation have one orbit of each weight \(0,1,2,3\). Pair weights \(0,1\) and \(2,3\) by single toggles.

This includes the identity and its transvection partner for \(q=2\). For \(q>2\) interchange the identity and \(C\) directly.

## 3. Repeated semisimple components

Now handle the remaining nonidentity semisimple vertices with only self-dual irreducible factors and at least one repeated one. In the binary case every repeated factor here has \(d>1\). On its multiplicity space take a hyperbolic \(E\)-plane with isotropic basis \(w,z\) and \(H(z,w)=1\), and choose \(v=w\). Such a plane exists by surjectivity of the finite-field norm. On that plane \(x\) is scalar \(\theta\) over \(E\). The product \(xt_v\) is upper triangular in this pair of \(E\)-lines with added block \(a\mapsto\theta c\operatorname{Tr}_{E/k}(a)\). The elimination in §2 replaces this by multiplication by \(\theta c\ne0\). Thus we have created a single size-two chain over \(E\), preserving the characteristic polynomial. The partner fiber has an internal arrow by §2 and is disjoint from all other such partner fibers, since its polynomial recovers the semisimple source up to central scaling. It does not meet the identity pair, and it has not been used by the binary toggles.

The partner fiber contains at most two vertices. On the nondegenerate size-two chain of its unitary Jordan decomposition, norm-one scalar multiplication over \(E\) gives all squares in \(\Omega\) as determinants by §1. The determinant index in \(U\) bounds the number of \(S\)-classes, hence the number after projection. Since the source has arrows both ways with every vertex of this fiber, use a swap for a singleton, and for two vertices either a three-cycle through their internal edge or a swap and the unused loop. Use the internal permutations of §2 on other nonsemisimple fibers.

## 4. Regular semisimple vertices

We show that a regular semisimple vertex having only self-dual irreducible factors has an arrow to every other distinct regular semisimple projective vertex. Let \(F(X)\) be the characteristic polynomial of its lift. Decompose into self-dual simple summands as in §1. As \(v\) varies the values \(h_i=H_i(v_i,v_i)\in E_{0,i}\) are arbitrary independently by the norm, including zero. The condition that \(v\) be isotropic is one surjective \(\mathbb F_q\)-linear equation on the \(h_i\), namely \(\sum_i\operatorname{Tr}_{E_i/k}(h_i)=0\). On \(E_{0,i}\) this trace is the trace to \(\mathbb F_q\) since \(d_i\) is odd.

By the determinant formula, the subtracted polynomial in passing to \(xt_v\) is
\[
         c F(X)\sum_i\operatorname{Tr}_{E_i/k}
                      \left(\frac{\theta_i h_i}{X-\theta_i}\right),
\]
where the trace acts on coefficients, fixing \(X\). As a linear map on the parameters this is injective by the distinct simple poles and their residues. On the isotropic hyperplane the image therefore has dimension \(n-1\) over \(\mathbb F_q\). It is contained in the space of polynomials \(L\) with zero leading and constant terms (relative to degree \(n\)) satisfying
\[
                       L(X)=F(0)X^n\overline{L(X^{-1})}.
\]
Indeed both characteristic polynomials are self-dual with the same constant. This space has dimension \(n-1\) by pairing coefficients, with a one-dimensional fixed line if \(n\) is even. Thus every difference between \(F\) and another determinant-one regular unitary polynomial is realized. A nonzero difference gives \(v\ne0\). The semisimple conjugacy observation in §1 gives the desired arrow.

For clarity there is at least one determinant-one regular semisimple vertex with a pair of distinct dual irreducibles. For even \(n\ge4\) take an element of multiplicative order \((q^n-1)/(q+1)\). Its orbit under \(a\mapsto a^{-q}\) has length \(n\). For every proper divisor \(j\mid n\) the order would otherwise divide \(q^j-(-1)^j\). The chosen order exceeds \(q^{n/2}+1\) except for \(n=4,q=2\), where the order 5 divides neither 3 nor \(2^2-1\). The product over the orbit is one by the geometric sum formula. For odd \(n\) take an orbit of length \(n-1\) from a generator of \(\mathbb F_{q^{n-1}}^\times\), and one norm-one eigenvalue to correct the determinant. The orbit length follows by the same divisor bound, using \(q\ge3\) if \(n=3\). The product of the orbit is fixed under \(a\mapsto a^{-q}\), hence belongs to \(\Omega\). These even orbits give dual pairs over \(k\), realized on a simple module and its Hermitian dual by a matrix and its inverse adjoint. This constructs the needed vertex explicitly.

Use a cyclic shift on the regular vertices having only self-dual factors if there are at least two. If there is just one, swap it with a regular vertex having a dual pair. All unused vertices with a dual pair have internal permutations by §2. This exhausts the vertices, proving the claim.
