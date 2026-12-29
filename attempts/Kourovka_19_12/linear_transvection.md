# Every transvection target in the projective special linear groups

**Claim.** For every prime power \(q\) and \(n\ge3\), the transvection multiplier in \(\mathrm{PSL}_n(q)\) satisfies the original inequality for every normal subset. The argument has no restriction on rank or field size.

We use the ordinary relation \(X\to Y\) if \(Y\subseteq XC\). In \(\mathrm{SL}_n(q)\) all nonidentity transvections \(1+v\varphi\), with \(\varphi(v)=0\), form one class because they are conjugate in \(\mathrm{GL}\) and a complementary coordinate to a two-block allows arbitrary determinant in the centralizer. The inverse class is the same. Thus an arrow can be reversed. Projective classes are the orbits of the special linear classes under central scaling. The matching below is constructed on those orbits. We use loop to mean \(X\to X\) here.

Interchange the identity and \(C\). The next two steps give loops on many other vertices. We will use some of the looped vertices as partners in step 3.

## 1. Rational eigenvalues

Let \(x\) lift a remaining vertex and suppose it has an eigenvalue \(\lambda\in\mathbb F_q\). Choose an eigenvector \(v\) with \(\operatorname{im}(x-\lambda I)\not\subseteq\langle v\rangle\). If the rank is one, the eigenspace has dimension \(n-1\ge2\), so this is possible. The scalar case was already removed. Take a linear functional \(\varphi\) killing \(v\) and not killing that image. For \(A=1+v\varphi\) of determinant one, \(A^{-1}xA-x=v(\lambda\varphi-\varphi x)\) has rank one. The relative matrix \(x^{-1}A^{-1}xA\) has determinant one and differs from the identity by rank one, so is a transvection. This gives a loop.

## 2. Nonsemisimple elements without rational eigenvalues

Work on any nontrivial Jordan chain over a residue field \(E=\mathbb F_{q^d}\), \(d\ge2\), from the primary decomposition. Over the ground field this is an \(e\times e\) block matrix with \(e\ge2\), diagonal blocks \(T\) equal to multiplication by a degree-\(d\) element \(\theta\), and identity on the first superdiagonal. This is the usual rational realization of an elementary divisor \(P^e\) (the irreducibles over a finite field are separable). Extend all changes of basis by identity elsewhere.

On \(E\), the \(\mathbb F_q\)-endomorphisms are uniquely \(\sum_{i=0}^{d-1} c_i z^{q^i}\) as functions of \(z\), by the root bound and dimension. The commutators \(TH-HT\) are precisely those with \(c_0=0\) since \(\theta^{q^i}\ne\theta\) for \(0<i<d\). Choose \(\lambda\ne1\) in \(E^\times\) of norm 1, possible since the norm kernel has order \(1+q+\cdots+q^{d-1}\). Put \(\beta=\lambda-1\), \(B\) multiplication by \(\beta\), and \(R(z)=\operatorname{Tr}_{E/\mathbb F_q}(\beta z)\) valued in the subfield line. This has rank one. Choose \(H\) so \(TH-HT=R-B\).

Let \(y\) be \(x\) with \(R\) added in position \((1,e)\). It has the same determinant, so \(x^{-1}y\) is a transvection. The following determinant-one matrices \(A\) give \(xA=Ay\) directly.

* For \(e=2\), take the upper triangular block matrix with diagonal \(I,I+B\) and upper block \(H\). Its determinant is \(\operatorname{Norm}(\lambda)=1\).
* For \(e\ge3\), take identity with additional blocks \(H,B\) in positions \((1,e),(2,e)\) respectively. The contribution \(B\) to the commutator occurs in \((1,e)\), since \(B\) commutes with \(T\).

This proves a loop even in a class split from \(\mathrm{GL}\).

## 3. Repeated semisimple factors

Suppose \(x\) is semisimple with no rational eigenvalue and some irreducible \(P\) repeated. Its full linear centralizer has surjective determinant, by the norm on a single simple summand, so its characteristic polynomial determines its special linear class. On two equal summands replace
\[
           \begin{pmatrix}T&0\\0&T\end{pmatrix}
             \quad\text{by}\quad
           \begin{pmatrix}T&R\\0&T\end{pmatrix}
\]
with \(R(z)=\operatorname{Tr}_{E/\mathbb F_q}(z)\). The new matrix is nonsemisimple, since its off-diagonal block has nonzero coefficient \(c_0=1\) and cannot be eliminated by a commutator with \(T\). More explicitly, a semisimple module would have an invariant complement to the first summand and its graph would give just such a commutator. The relative matrix is a transvection and the characteristic polynomial is unchanged.

For each projective source choose any such partner. It is disjoint from the previous identity pair and from the semisimple sources. Two outputs identified projectively have characteristic polynomials equal after central scaling. The corresponding semisimple sources must then coincide projectively by the determinant observation above. This proves injectivity without an equivariant rule for choosing \(P\) or a splitting label. Interchange the pairs and retain all unused loops of steps 1–2.

## 4. Squarefree polynomials without linear factors

Every two *distinct* remaining projective vertices have an arrow. Choose determinant-one lifts, use one common block for the common factors of the two squarefree polynomials, and use companion matrices on the remaining relatively prime polynomials. Those polynomials are monic of the same positive degree with equal constant term, so the companions differ just in one nonzero column difference and have the same determinant. The relative matrix is a transvection. Again the norm on a simple summand ensures the desired special linear classes.

There are at least two vertices here. The norm-one subgroup of \(\mathbb F_{q^n}^\times\) has order \(1+q+\cdots+q^{n-1}\). For \(n\ge4\) exclude at most \(\sum_{j=1}^{\lfloor n/2\rfloor}q^j\) elements in proper subfields. At least \(q^{n-1}\) remain, and each projective class accounts for at most \(n\gcd(n,q-1)\) by Frobenius and scalar multiplication. We have \(q^{n-1}\ge2n(q-1)\) for \(n\ge4\) (start at 4 and increase \(n\)). For \(n=3\) remove exactly \(z=\gcd(3,q-1)\) elements of the ground field. The remaining \(q^2+q+1-z\) are at least \(6z\), also for \(q=2,3,4\). A cyclic shift of the remaining vertices completes the permutation.

The conclusion also holds for these multipliers in \(\mathrm{PSL}_2(q)\) when simple by the previously known all-target result. The argument here for \(n\ge3\) uses neither the all-target rank-two result nor a large-field estimate.
