# Further classical groups

These are partial applications of the argument in [type_A.md](type_A.md). They leave uncovered prime pairs. The arguments after the numerical inequality are on paper.

## 1. A more flexible class product lemma

Let \(M_h\) denote the largest geometric eigenvalue multiplicity of \(h\). The product lemma in §1 of the type A argument still holds if
\[
 M_x+M_y\le n,
\]
provided that in the equality case at least one of \(x,y\) has two different **positive** multiplicities.

In fact the matrix inequality there strengthens to
\[
 n(B(m)-B(w))\le M\left(\binom n2-B(c)\right)
\]
when every row sum is at most \(M\). It is strict if there is a positive row sum less than \(M\) and there are at least two positive columns. With the same notation for a column \(u\) and its complement \(v\), use
\[
 (a+b)^2u_i v_i + (b u_i-a v_i)^2
 = (u_i+v_i)(b^2 u_i+a^2 v_i)
 \le M(b^2u_i+a^2v_i).
\]
Sum on \(i\), cancel \(a+b\), and sum over the columns. This is the Lean theorem `SylowTransport.transport_general`. Thus in (3) of the type A argument the coefficient \(1/2\) can be replaced by \(M_h/n\), with strictness for nonuniform positive multiplicities and a character with more than one column. If a term in the triangular expansion has only one column, the strictness follows from \(B(c')>B(c)\) and \(M_h>0\). Adding the two estimates in (4) gives the claim.

## 2. Symplectic groups in characteristic two

Let \(q\) be even, \(G=\mathrm{Sp}_{2m}(q)\) simple, \(m\ge2\). Take odd primes \(r,s\mid |G|\). Put
\[
 k=\operatorname{ord}_r(q^2),\quad h=\operatorname{ord}_s(q^2)
\]
and reorder so \(k\le h\). These integers are at most \(m\). The following conditions suffice, each separately.

1. \(3k\le m\) or \(2k=m\).
2. \(2k<m<3k\) and the remainder of \(m\) on division by \(h\) is at most \(k\).

In particular this proves the equal-prime cases with \(2k\le m\), as well as every pair with \(h\le m/2\). For the latter implication in the second range, \(m/3<k\le h\le m/2\) gives \(m\bmod h=m-2h<k\).

**Blocks and factorization.** An order-\(r\) symplectic block of dimension \(2k\) with no fixed vector has \(2k\) different eigenvalues. Indeed if \(\operatorname{ord}_r(q)=k\) is odd use an irreducible \(k\)-dimensional multiplication block and its dual. Otherwise \(\operatorname{ord}_r(q)=2k\), so take a norm-one multiplier in \(\mathbb F_{q^{2k}}\) over \(\mathbb F_{q^k}\). It preserves \(\operatorname{Tr}_{\mathbb F_{q^k}/\mathbb F_q}(a b^{q^k}+a^{q^k}b)\), a nondegenerate alternating form. The analogous block exists for \(s,h\).

Use \(t\) copies of the first block and identity on a space of dimension \(2c=2(m-tk)\). Use \(t'\) copies of the second and identity on the remaining space. In case 1 take
\[
 t=\lceil m/(2k)\rceil,\qquad t'=\lceil m/(2h)\rceil .
\]
Both largest multiplicities are at most \(m\), and \(c\ge k\). Indeed for \(m/k\ge3\), \(\lceil m/(2k)\rceil\le m/k-1\), as is seen separately on \([3,4]\) and \([4,\infty)\). For \(m=2k\) this is immediate. The first class has at least three distinct eigenvalues, so if its maximum is \(m\) the positive multiplicities cannot all be equal.

In case 2 take \(t=1,\ t'=\lceil(m-k)/h\rceil\). The remainder hypothesis ensures \(ht'\le m\). Now \(c=m-k\ge k\). The first maximum is \(2(m-k)\) and the second is at most \(2k\), since \(t'\le m-k<2k\) and \(m-ht'\le k\). The first multiplicities are nonuniform. This adjustment matters, for example when \(m=5,k=2\) the case 1 choice would leave \(c=1\).

Take a Singer element \(z\) of order \(q^m+1\) in \(G\). It is regular semisimple in \(\mathrm{GL}_{2m}(q)\), since no proper subfield of \(\mathbb F_{q^{2m}}\) has a multiplicative group of that size. The preceding lemma gives an **odd** number of factorizations \(XY=z\) in the two general linear classes. The inverse-transpose automorphism relative to the symplectic form preserves each class, since the multisets of eigenvalues are inverse-stable. It fixes \(z\). Acting on the factorizations, this involution has a fixed point. Hence we may take \(X,Y\in G\), with the specified eigenvalues and orders. No assertion about fusion of symplectic classes is needed.

**Overgroups.** The models \((m,q)=(3,2),(4,2)\) are in the replayed grid. Otherwise, by [the Singer overgroup list, equation (5.8)](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-derangements-in-simple-permutation-groups/789C0F1DA9E6D0C08D9C930CFA5771AD), the maximal overgroups of \(z\) are one orthogonal group preserving a quadratic refinement \(Q_0\) of the alternating form and one extension field normalizer for each prime \(b\mid m\). Realize the Singer space as \(\mathbb F_{q^{2m}}\) with the form above for \(k=m\). Each field structure is the indicated subfield \(E_b=\mathbb F_{q^b}\), with the extension alternating form obtained using the trace to \(E_b\). These are the overgroups in the list since each contains the Singer element and is unique of its type.

For \(b\nmid k\), the normalizer cannot contain a Sylow \(r\)-subgroup. The \(r\)-rank of \(G\) is at least \(\lfloor m/k\rfloor\) by independent blocks. In \(\mathrm{Sp}_{2m/b}(q^b)\) it is at most \(\lfloor m/(bk)\rfloor\). Indeed an elementary abelian subgroup has simultaneous weights closed under \(q^b\)-powers and inversion. Each nontrivial such orbit has size \(2k\) since \(\operatorname{ord}_r(q^{2b})=k\), and spans one character direction. These directions must span the dual by faithfulness. The normalizer quotient adds at most one, and only for \(b=r\). In that case \(2k\mid b-1\), so \(d=\lfloor m/k\rfloor\ge2\) and \(d>1+\lfloor d/b\rfloor\) since \(b\ge3\). The rank bound also shows that these exclusions persist for every choice of full Sylow on the first side.

**One extra element.** We now escape the orthogonal group and all remaining extension overgroups simultaneously. Take the primes \(b\mid\gcd(k,m)\) for which \(X\) belongs to that normalizer. Since \(r\nmid k\), the element \(X\) acts linearly over each \(E_b\). Let \(d\) be the product of these distinct primes, with empty product one. Then \(X\) is linear over the compositum \(E_d\), and \(d\mid k,\ d\mid c\). Its fixed space \(W\) of dimension \(2c\) is nondegenerate as the 1-eigenspace of a semisimple isometry, and is an \(E_d\)-space. The extension form on it is nondegenerate, since the base-field form is its trace.

Choose a nondegenerate \(E_d\)-subspace \(B\subseteq W\) of base dimension \(2k\). Take a fixed-point-free order-\(r\) isometry \(u_0\) on \(B\), linear over \(E_d\), using the same block construction with parameters \(q^d,k/d\). Act trivially on \(B^\perp\). If \(q=2,k=1\), choose \(B\) to be a hyperbolic plane for \(Q_0\) inside \(W\). This is possible since \(c=\lfloor m/2\rfloor\ge2\) after the small exclusions, and a nondegenerate quadratic space of dimension at least four over a finite field contains a hyperbolic plane. In this case \(d=1\).

Write \(F\) for the alternating form. For any nonzero \(a\in B\) let \(T_a(v)=v+F(v,a)a\). We take \(u=T_a u_0 T_a^{-1}\). There is a choice of \(a\) for which \(u\) does not preserve \(Q_0\). On \(B\) a fixed-point-free odd-order isometry \(u_0\) preserves exactly one quadratic refinement of \(F\). Existence follows by summing the odd number of translates of a refinement. Uniqueness follows because two refinements differ by the square of a linear functional, and \(u_0\) fixes no nonzero functional there. But
\[
 Q_0(T_a v)=Q_0(v)+(Q_0(a)+1)F(v,a)^2.
\]
If \(q>2\), any two independent directions in \(B\) can each be scaled to give \(Q_0(a)\ne1\). The resulting two refinements differ. If \(q=2\), use two independent nonzero singular vectors from a hyperbolic plane, available by the choice of \(B\) or its dimension. Thus one translate differs from the unique invariant refinement.

For every prime \(b\mid d\), this same \(u\) is outside the extension normalizer. It would have to be \(E_b\)-linear by its order. So would \(u u_0^{-1}=T_a T_{u_0a}\). If \(a,u_0a\) are independent over \(\mathbb F_q\), the image of \(T_a T_{u_0a}-1\) is their two-dimensional span, by the independent linear functionals in the transvections. They are independent since \(k\ge b\ge2\) precludes order-\(r\) eigenvalues in \(\mathbb F_q\). For \(b>2\) this image cannot be an \(E_b\)-space. For \(b=2\) dependence over \(E_2\) would give an eigenvalue of \(u_0|_B\) of order \(r\) in \(\mathbb F_{q^2}\), forcing \(k=1\), again impossible.

Finally \(u\) commutes with \(X\) since \(X\) is identity on \(W\). Enlarge \(\langle X,u\rangle\) and \(\langle Y\rangle\) to Sylows. Their join contains \(z\) and escapes every overgroup listed, proving the stated cases.


## 3. A construction using a split space

Here \(q\) can be odd. Let \(m\ge3\), and let \(r,s\) be odd primes not dividing \(q\). Suppose, after interchanging them if needed, that
\[
 e=\operatorname{ord}_r(q)\ \text{is even},\qquad
 e\le m,\qquad \operatorname{ord}_s(q)\le m.
\]
Then the Sylow generation conclusion holds for

* \(\mathrm{PSp}_{2m}(q)\) when \(q\) is odd,
* \(\mathrm{P}\Omega^+_{2m}(q)\) for either parity of \(q\), provided \(m>e\) or \(m\ge5\).

We only consider simple groups. Use \(V=A\oplus A^*\) over \(\mathbb F_q\), with \(\dim A=m\). The form in the symplectic case is \(F((x,f),(y,g))=g(x)-f(y)\). In the orthogonal case take \(Q(x,f)=f(x)\), with \(F\) its polar form. Both groups contain the subgroup \(L=\mathrm{SL}(A)\) acting naturally and contragrediently. In the orthogonal case this subgroup lies in \(\Omega\) by perfectness. Each prime divides \(|L|\), using the factor \(q^2-1\) for order one. The type A result gives Sylows \(P,R\) for \(r,s\) generating \(L\). Indeed the images may be chosen to generate the projective quotient. Then \(\langle P,R\rangle Z(L)=L\) implies \(\langle P,R\rangle=L\) by perfectness. We can prescribe \(P\) by conjugacy.

### 3.1. An enlargement of the first Sylow

Put \(e=2k\), \(K=\mathbb F_{q^{2k}}\), \(\bar x=x^{q^k}\). Take \(j=\lfloor m/e\rfloor\) blocks \(K\) in \(A\), with a remaining trivial space. Use a Sylow \(r\)-subgroup of \(K^\times\) independently on each block, together with a Sylow \(r\)-subgroup of the permutations of the \(j\) blocks. This lies in \(L\) since \(r\nmid q-1\). Its order is the full \(r\)-part of \(|L|\), as the only contributing indices are \(ei\) and \(v_r(q^{ei}-1)=v_r(q^e-1)+v_r(i)\). The multipliers have norm one over \(\mathbb F_{q^k}\).

Identify the dual of each block with \(K\) by \(y\mapsto(x\mapsto\operatorname{Tr}_{K/\mathbb F_q}(y\bar x))\). Then each multiplier acts identically on the two copies. On the first block and its dual, take the graph \(y=\lambda x\), where \(\lambda\ne0\). Its orthogonal complement in that pair of blocks is the graph \(y=\mu x\) for \(\mu=\bar\lambda\) in the symplectic case and \(\mu=-\bar\lambda\) in the orthogonal case. Choose \(\lambda\ne\mu\). This makes both graphs nondegenerate for the bilinear form. On the first graph act by a multiplier \(\alpha\in K\) of order \(r\), and on the second graph and the rest of \(V\) act trivially. Denote this isometry by \(u\). Preservation of \(Q\) in the orthogonal case follows directly from \(\alpha\bar\alpha=1\). As an odd-order isometry it lies in \(\Omega\), since the full orthogonal group modulo \(\Omega\) is a 2-group.

The conjugates of \(u\) by \(P\) act this way on individual pairs of blocks and commute. Thus \(\langle P,u\rangle\) is an \(r\)-group. The two off-diagonal blocks of \(u\) on the first pair are invertible, as is seen by changing coordinates between the two graphs. When \(m=e\ge4\), we also choose both diagonal blocks invertible. Indeed the coordinate matrix is
\[
 \frac1{\lambda-\mu}\begin{pmatrix}
 \lambda-\mu\alpha & \alpha-1\\
 \lambda\mu(1-\alpha) & \lambda\alpha-\mu
 \end{pmatrix}.
\]
The ratio \(\mu/\lambda\) ranges over the norm-one group of order \(q^k+1>3\), and only \(1,\alpha,\alpha^{-1}\) need avoidance. In the odd symplectic case specifically take \(\bar\lambda=-\lambda\), which works since \(\alpha\) has odd order greater than one.

### 3.2. Extracting the two unipotent radicals

For \(a\in A\), \(f\in A^*\) with \(f(a)=0\), the elementary transformations in \(L\) include
\[
 I+tD(a,f),\quad
 D(v,w)z=F(z,w)v+\delta F(z,v)w,\qquad t\in\mathbb F_q,
\]
where \(\delta=1\) for symplectic and \(-1\) for orthogonal. For orthogonal singular vectors here we require the displayed pairs to span a totally singular space, as the indicated elementary pairs do. Conjugation by an isometry simply moves both arguments.

Write \(H=\langle L,u\rangle\). We first find a nonzero \(a\in A\), an \(f\in A^*\) with \(f(a)=0\), and \(g\in H\) fixing \(a\) such that the \(A\)-projection \(b\) of \(g f\) is independent of \(a\). We likewise need the assertion with \(A,A^*\) interchanged.

If \(m>e\), take \(g=u\), \(a\) outside the first block in its chosen complement, and \(f\) nonzero in the first dual block. The invertible off-diagonal entries give both assertions.

Suppose now \(m=e\). Choose \(x\in A,\ y\in A^*\) nonzero with \(y(x)=0\) so that both projections of \(U=\langle ux,uy\rangle\) have dimension two. For fixed nonzero \(x\), the possible \(y\)'s form a hyperplane. Each projection dependence forbids at most one line in it, by the invertibility of all four blocks. Two proper subspaces cannot cover a vector space. Set \(g=I+D(ux,uy)\in H\). It fixes \(U^\perp\) pointwise. Write \(B,C\) for the projections of \(U\) in \(A,A^*\).

For \(m\ge5\) the annihilator \(C^\circ\) has dimension \(m-2>2\), so choose \(a\in C^\circ\setminus B\). Likewise choose a dual vector in \(B^\circ\setminus C\). For \(m=4\) only the odd-characteristic symplectic case is asserted. There we first choose \(x\) so that the two projections of \(ux\) pair nontrivially. In the displayed matrix write the first column as \((a_0,c_0)^t\). Then the pairing is \(\operatorname{Tr}_{K/\mathbb F_q}(c_0\bar a_0 x\bar x)\). Here \(\mu=\bar\lambda\) and
\[
 c_0\bar a_0+\bar c_0 a_0
 =\frac{\lambda}{2}(\alpha-\alpha^{-1})\ne0 .
\]
Consequently a suitable \(x\) exists by norm surjectivity and the nondegenerate trace pairing. We can now choose \(y\) as above. In this case \(B,C\) do not annihilate each other, so the same choices outside \(B,C\) are possible in their respective two-dimensional annihilators.

With \(a\in C^\circ\setminus B\), \(g\) fixes \(a\). On \(A^*\) the map \(f\mapsto\operatorname{pr}_A((g-I)f)\) has rank two, because the projections of \(ux,uy\) in \(A\) are independent and the two corresponding linear functionals on \(A^*\) are independent. Hence on the hyperplane \(f(a)=0\) its rank is at least one. A nonzero image \(b\in B\) is independent of \(a\). The dual argument works as well.

Finally write \(gf=b+f'\) with \(f'(a)=0\). In \(H\) multiply \(I+tD(a,gf)\) by \(I-tD(a,f')\). In block coordinates this is an upper unipotent element with off-diagonal block
\[
 t(a b^{\mathsf T}+\delta b a^{\mathsf T})+\eta\,a a^{\mathsf T}
\]
up to a common sign depending on the convention for \(F\). In the orthogonal case \(\eta=0\) because \(f'(b)=Q(gf)=0\). In the odd-characteristic symplectic case the double product contributes only the indicated square term, which can be removed by replacing \(b\) with \(b+\eta a/(2t)\) in the expression for \(t\ne0\), with the sign adjusted if necessary. Thus a nonzero scalar multiple of a symmetrized or alternating pair of independent vectors belongs to the upper radical in \(H\). The group \(L\) is transitive on ordered independent pairs since \(m\ge3\). Conjugation and addition give all alternating matrices in the orthogonal case and all symmetric matrices in the odd symplectic case, using differences of pairs to obtain the diagonal squares. Interchanging the summands gives the full lower radical too.

These two radicals and \(L\) contain all elementary root groups of the split group, namely the difference roots from \(L\), the positive and negative sum roots, and in type C the long roots from the diagonal entries. By elementary generation of the split symplectic and derived orthogonal groups they generate the desired group. Thus enlarging \(\langle P,u\rangle\) and \(R\) to Sylows gives the required pair, and the same is true in the simple quotient.


## 4. Both primes require the full rank

There is a different argument in the opposite range. It needs neither the type A character argument nor an unused block. Let \(m\ge13\), \(q=p^a\), and let \(r,s\ne p\) be odd prime divisors of the simple group in question such that
\[
 \operatorname{ord}_r(q^2)=\operatorname{ord}_s(q^2)=m .
\]
Then the conclusion holds for \(\mathrm{PSp}_{2m}(q)\), both \(\mathrm{P}\Omega^\pm_{2m}(q)\), and \(\mathrm{P}\Omega_{2m+1}(q)\) for odd \(q\). This includes \(r=s\). The conservative rank cutoff keeps the argument outside all exceptional tables used below.

### 4.1. Ingredients and target choices

Call the type of the prime negative if \(\operatorname{ord}_r(q)=2m\), and positive if \(\operatorname{ord}_r(q)=m\), in which case \(m\) is odd. A negative block of rank \(j\) is obtained from the norm-one multipliers on \(\mathbb F_{q^{2j}}\) over \(\mathbb F_{q^j}\). It has torus order \(q^j+1\). It preserves a minus-type quadratic form
\[
 Q_-(u)=\operatorname{Tr}_{q^j/q}(u^{q^j+1}).
\]
Indeed the polar form is nondegenerate, and there are \(1+(q^{j-1}-1)(q^j+1)\) zeros by norm surjectivity, the minus-type count. It also has an invariant symplectic form, by tracing the natural alternating form on the two-dimensional space over \(\mathbb F_{q^j}\). A positive block uses a multiplication action on \(\mathbb F_{q^j}\) and its dual and has torus order \(q^j-1\). Its two summands are totally singular for the split quadratic form, and it also preserves the standard alternating form.

Take order-\(r\) and order-\(s\) elements \(x,y\) on the corresponding blocks of rank \(m\), with a trivial orthogonal line added in odd dimension. The negative block is irreducible, and a positive block consists of two distinct dual irreducibles of dimension \(m\). The inverse orbit is different because the order of \(q\) modulo that prime is odd. All eigenvalues are distinct. These elements lie in the required special or derived groups by odd order. For even-dimensional orthogonal groups the order formula forces precisely the indicated sign of the ambient group, since the only contributing factor is \(q^m\mp1\). The projective classes are regular semisimple, since their lifts have distinct eigenvalues and the central kernel has order prime to \(p\).

We use [Guralnick–Malle, Lemma 2.1, Theorem 2.2 and Table 1](https://arxiv.org/pdf/1005.3756). The targets below contain a long negative block of dimension \(e=2j\) with \(e\ge22\) and \(e>N/2\), where \(N\) is the natural dimension. On that block take a multiplier of order \(R\) as follows. Take a primitive prime divisor \(\ell\) of \(p^{ae}-1\), so \(\operatorname{ord}_\ell(q)=e\). If \(\ell>2e+1\), use \(R=\ell\). Otherwise the primitive part \(\Phi_e^*(q)\) exceeds \(2e+1\) by Lemma 2.1, so it contains at least one further primitive prime factor counted with multiplicity. Use the product of \(\ell\) and one such factor for \(R\). In either case \(R\mid q^j+1\) and the block is irreducible. This choice supplies both the size hypothesis of Theorem 2.2 and a divisor excluding smaller fields.

Use these targets \(z\).

* **Even-dimensional orthogonal.** Take \(j=m-1\), with identity on a complementary plane of the sign giving the ambient form.
* **Symplectic, \(q\) odd.** Use \(j=m-1\), with identity on a complementary symplectic plane.
* **Symplectic, \(q\) even.** When both primes are negative, take \(j=m-1\), with a nontrivial norm-one multiplier on a negative plane. The total quadratic sign is positive. When at least one prime is positive and \(q>2\), take \(j=m-1\) with a nonidentity split multiplier on a positive plane, giving negative total sign. If a prime is positive and \(q=2\), take \(j=m-2\) and two negative planes with order-three multipliers, giving negative total sign. All three choices have no eigenvalue one. Each preserves a unique quadratic refinement of the alternating form, by the argument in §2.
* **Odd-dimensional orthogonal.** If either prime is positive, take \(j=m\) with one fixed line. If both are negative, take \(j=m-1\) with a negative plane acted on nontrivially without fixed points and one fixed line. The plane action can be chosen in \(\Omega\). Use an odd-order nonidentity norm-one multiplier when \(q+1\) has an odd prime factor. Otherwise \(q\equiv3\bmod4\), and use \(-I\) on the plane. On an anisotropic plane the determinant of the quadratic form is then a square, so \(-I\), a product of the two orthogonal basis reflections, has trivial spinor norm. In each case the fixed line has an orthogonal complement of different sign from that of at least one chosen factor.

By [Gow's class product theorem, as recalled in §1 of Guralnick–Malle](https://arxiv.org/pdf/1009.6183), the image of \(z\) in the simple group is a product of elements of the projective classes of \(x,y\). Let \(H\) be the full preimage of the subgroup generated by these two factors in the natural special symplectic or derived orthogonal group. It contains \(z\) and conjugates \(X,Y\) of the specified lifts. We prove that \(H\) is the full natural group.

### 4.2. Applying the large primitive divisor theorem

First \(H\) is irreducible. In even dimension a negative factor suffices, while a positive factor allows only dimension \(m\) for a proper nonzero invariant subspace. The target has no such subspace since the long block has dimension \(>m\) and its complement has smaller dimension. In odd dimension the long block has dimension \(>m+1\) and excludes both \(m\) and \(m+1\). The only remaining possibilities for common proper nonzero subspaces are a line or a hyperplane, by the decomposition of the factors. Taking perpendiculars reduces this to a line. Each factor has just one invariant line and fixes it pointwise. Since the projective kernel in odd dimension is trivial, a common invariant line would therefore be fixed pointwise by \(z\). The target has just one **fixed** line, even when its short plane action is \(-I\). The opposed complement signs now exclude this possibility.

The short blocks have orders prime to \(R\), so a power of \(z\) acts just on the long block and has order \(R\). Apply Theorem 2.2 to \(H\le\mathrm{GL}_N(q)\). The exceptional table stops in dimension nine. A proper subfield normalizer is impossible. For \(b\) a proper divisor of \(a\) the subfield normalizer consists of scalars times \(\mathrm{GL}_N(p^b)\). Its order is prime to \(\ell\), as \(\ell\nmid q-1\) and \(\operatorname{ord}_\ell(p^b)=ae/b\ge2e>N\).

In odd dimension a possible extension degree divides \(\gcd(2m+1,e)\), which is one or three. For three, \(X\) must be linear over the extension since \(r\ge2m+1>3\). Its one-dimensional fixed space makes that impossible.

In even dimension \(\gcd(2m,e)=2\), including the \(j=m-2\) choice because there \(m\) is odd. Thus a proper extension must have degree two. Both factors and the order-\(R\) power of \(z\) would be linear over this field by odd order. A positive factor rules this out because its two nonisomorphic irreducible summands have odd dimension \(m\) and must be preserved by the commuting field.

If both factors are negative, \(j=m-1\). Let \(E\) be the commuting field of order \(q^2\) in the endomorphism algebra. The centralizer algebra of \(X\) is the field of order \(q^{2m}\). Adjoint with respect to the preserved nondegenerate bilinear form acts there as the \(q^m\)-power map, since it sends the generating multiplier \(X\) to \(X^{-1}\). In particular it preserves \(E\). The long block of the order-\(R\) element is the image of that element minus identity. It is nondegenerate and stable under \(E\). Restriction embeds \(E\) into its centralizer field and respects adjoints. But on this block adjoint is the \(q^{m-1}\)-power map, by the same inverse-multiplier calculation. Its action on \(E\) differs from the \(q^m\)-power map, a contradiction.

### 4.3. The classical alternative

There remains the alternative that \(H\) contains a full classical group in the natural representation. The special linear group is too large. For a square field the natural special unitary group preserves no nonzero bilinear form over the scalar field, by the norm-one diagonal matrices in [the dimension bounds, §4](rank_bounds.md). In odd characteristic the natural symplectic and orthogonal groups cannot preserve each other's forms. Their natural modules are absolutely irreducible, so invariant bilinear forms are unique up to scalar, and a nonzero alternating form cannot be symmetric. In even dimension the two orthogonal derived groups have distinct orders with ratio less than two, so neither can contain the other. In even characteristic a symplectic group is too large to be contained in the orthogonal group. Thus it suffices to address a subgroup of a symplectic group in even characteristic containing \(\Omega(Q)\) for a quadratic form \(Q\). Its polar form can be taken to be the given alternating form by uniqueness up to scalar.

Here is a justification that a proper such subgroup must preserve \(Q\). Write \(O=O(Q)\) and suppose \(\Omega(Q)\le H\le G=\mathrm{Sp}(V)\). For any \(h\in H\), the forms \(Q\) and \(Q\circ h^{-1}\) differ by \(F(-,v)^2\) for some \(v\). There is a nonsingular vector \(w\in v^\perp\), since this hyperplane cannot be totally singular. The orthogonal symmetry of axis \(w\) belongs to \(O\cap hOh^{-1}\) and has Dickson invariant one in both orthogonal groups, as its difference from identity has rank one. Hence \(Oh\subseteq HO\), using that \(\Omega(Q)\) has index two in \(O\). It follows that \(HO\) is a subgroup.

If \(h\notin O\), then \(v\ne0\). Some nonzero \(Q\)-singular vector \(u\) satisfies \(F(u,v)\ne0\), since singular vectors span this space. The symmetry on \(u\) for the second form is a nonidentity symplectic transvection in \(HO\). Conjugating by \(O\), transitive on nonzero singular vectors including their rescalings, gives all transvection parameters on all singular axes. Here we use that squaring is onto in the field. Every nonsingular vector \(a\) is a sum of singular vectors \(b,a-b\) with \(F(a,b)=Q(a)\ne0\), by choosing and rescaling a singular \(b\) not perpendicular to \(a\). Conjugating one singular-axis transvection by another therefore also gives all nonsingular axes. Symplectic transvections generate \(G\), so \(HO=G\). Then \([G:H]\le2\), forcing \(H=G\) by simplicity. This proves the assertion about proper subgroups.

Finally \(z\) and at least one of \(X,Y\) have unique invariant quadratic refinements of opposite signs, by the target choices. They cannot lie in a common orthogonal group. This eliminates the last proper possibility and proves the full-rank claim.


## 5. Restricting scalars from a unitary group

Suppose \(m\ge6\), the primes \(r,s\) are odd and do not divide \(q\), and
\[
 k=\operatorname{ord}_r(q)\text{ is odd},\qquad 2k\le m,
 \qquad \operatorname{ord}_s(-q)\le m .
\]
Then the conclusion holds in \(\mathrm{PSp}_{2m}(q)\) for odd \(q\), and in \(\mathrm{P}\Omega^{(-1)^m}_{2m}(q)\) for either characteristic. The sign means plus in even rank and minus in odd rank.

Let \(K=\mathbb F_{q^2}\), \(t=\lfloor m/2\rfloor\ge3\), and use a Hermitian \(m\)-space with a hyperbolic part \(W\oplus W'\) of dimension \(2t\) over \(K\). Take the Hermitian form \(h\) linear in the first argument. Over \(\mathbb F_q\) use \(Q(v)=h(v,v)\) for the orthogonal case and \(F(v,w)=\operatorname{Tr}_{K/\mathbb F_q}(\delta h(v,w))\), \(\delta^q=-\delta\ne0\), for the odd symplectic case. In the orthogonal case the hyperbolic part is split, and if \(m\) is odd the remaining Hermitian line gives an anisotropic plane. The perfect group \(L=\mathrm{SU}_m(q)\) is contained in the natural group.

Again take generating Sylows \(P,R\) in \(L\) by the type A result and perfectness. We prescribe \(P\) on \(W\) and take its conjugate dual on \(W'\). In fact \(e_r(-q)=2k\), so \(r\nmid q+1\). The only factors of the unitary order contributing to the \(r\)-part have indices \(2ki\), and
\[
 v_r(q^{2ki}-1)=v_r(q^{2k}-1)+v_r(i).
\]
Use \(\lfloor t/k\rfloor\) coordinate blocks of dimension \(k\) in \(W\), each identified with \(\mathbb F_{q^{2k}}\) over \(K\), with independent Sylow \(r\)-multipliers and a Sylow \(r\)-permutation group on the blocks. This is a full Sylow by the displayed formula and acts trivially on the remaining coordinates. Since \(r\mid q^k-1\) is odd, the multipliers lie in \(\mathbb F_{q^k}\). As \(k\) is odd, a basis of \(\mathbb F_{q^k}\) over \(\mathbb F_q\) is a basis of \(\mathbb F_{q^{2k}}\) over \(K\). Thus these matrices have entries in \(\mathbb F_q\).

Use a basis \(1,\eta\) of \(K\) over \(\mathbb F_q\) to write \(W=W_0\oplus\eta W_0\), \(W_0=\mathbb F_q^t\). The group \(P\) acts in parallel on the two summands. Let \(D\) multiply by an element of order \(r\) on the first block of \(W_0\), fixing all remaining coordinates of \(W_0\). Act by \(D\oplus I\) on \(W\), by the contragredient over \(\mathbb F_q\) on its paired space \(W'\), and trivially elsewhere. This gives an isometry \(u\) of order \(r\). Its \(P\)-conjugates act on individual blocks and commute, so \(\langle P,u\rangle\) is an \(r\)-group.

**Recovering the full linear group on a summand.** In this paragraph all actions on \(W\) are extended contragrediently to \(W'\) and by identity on the leftover space. The group \(H=\langle L,u\rangle\) contains \(\mathrm{SL}_t(K)\) on \(W\), hence the parallel copies \(g\oplus g\) for \(g\in\mathrm{SL}_t(q)\). Commuting these with \(D\oplus I\) gives \([D,g]\oplus I\). The normal closure of these commutators under the parallel copies gives the full \(\mathrm{SL}_t(q)\) on \(W_0\) alone. Indeed \(D\) is nonscalar, including when \(t=k\) by irreducibility, and when \(k=1\) because \(t>1\). Some commutator is noncentral, since otherwise the central commutator map on the perfect group \(\mathrm{SL}_t(q)\) is trivial and \(D\) centralizes all elementary matrices. Now use simplicity modulo the center and perfectness.

Thus we have elementary shears between distinct coordinates \(i,j\) of \(K^t\) mapping the first base-field coordinate of \(j\) into the first base-field coordinate of \(i\). Conjugate by diagonal matrices in \(\mathrm{SL}_t(K)\), with independent nonzero entries in positions \(i,j\) and determinant corrected at a third position. This yields every rank-one base-field map from the \(j\)-th \(K\)-line to the \(i\)-th. Indeed multiplication by \(K^\times\) is transitive on its nonzero vectors and on its nonzero base-field linear functionals. Commutators through another coordinate give the elementary shears within each \(K\)-line. We have recovered \(\mathrm{SL}_{2t}(q)\) on \(W\).

**Recovering the isometry group.** A unitary transvection on a singular vector of \(W\) has image of its difference from identity equal to the corresponding \(K\)-line, of base dimension two. It is in the upper radical on \(W\oplus W'\). Its block is a rank-two alternating matrix in the orthogonal case or a rank-two symmetric matrix in the odd symplectic case. Conjugation by the recovered \(\mathrm{SL}_{2t}(q)\) gives the entire radical by addition. For alternating matrices use congruence to a single alternating pair, with determinant corrected off the supporting two-space. For odd symmetric matrices first diagonalize the rank-two block. Vary one of its supporting vectors by adding or subtracting a third independent vector, correcting determinants on a fourth. Subtract twice the original matrix from the sum of the two variants to obtain a nonzero rank-one square. All squares with all coefficients then follow by scaling and addition, since each field element in odd characteristic is a difference of two squares. The opposite radical follows in the same way. As in §3 this gives the full symplectic or derived split orthogonal group on the hyperbolic part.

If \(m\) is even we are done. If \(m\) is odd, the following elementary arguments extend to the last Hermitian line.

* In the symplectic case, conjugating by \(L\) gives all transvections along Hermitian singular vectors, using Witt extension and a determinant correction on a nonsingular line in the orthogonal complement of a hyperbolic pair. For a nonsingular \(a\), choose a singular \(b\) with \(h(a,b)\ne0\) and scale \(b\) so that \(\operatorname{Tr}(h(a,b))=h(a,a)\) and \(\operatorname{Tr}(\delta h(a,b))\ne0\). These are independent trace functionals, and any prescribed nonzero value of \(h(a,b)\) can be attained. Then \(a-b\) is singular and \(F(a,b)\ne0\). Conjugating singular-axis transvections produces all axes.
* In the orthogonal case every pair \(x,y\) of singular vectors perpendicular over the base field can be moved into the hyperbolic part by \(L\). Indeed the orthogonal complement of their \(K\)-span contains a Hermitian nonsingular vector, by its dimension. Move its line to the last line by an isometry and correct the determinant by scaling that last line. Thus \(H\) contains every elementary isometry \(I+tD(x,y)\) of §3 for singular perpendicular pairs in the whole space. This collection is stable under all orthogonal conjugations. It contains noncentral elements of the derived group, so simplicity of the projective group proves the claim.

Combining §§2, 3 and 5, for **every** simple symplectic group of rank \(m\ge6\) we now cover all pairs with
\[
 \operatorname{ord}_r(q^2),\ \operatorname{ord}_s(q^2)\le m/2.
\]
For odd \(q\), if one order for \(q\) is even, use §3. If both are odd they equal the orders for \(q^2\), and §5 applies. Even \(q\) was treated in §2. Pairs involving 2 or the field characteristic were already dealt with in the published results.
