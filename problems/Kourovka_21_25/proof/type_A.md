# A character argument for the linear and unitary families

This is a mathematical argument for a subfamily of Kourovka 21.25. It uses published character theory and maximal subgroup theorems. The combinatorial inequality has a separate Lean proof in `Transport.lean`. The representation theory and the application to groups are unformalized. The finite exceptions invoked below are certified in `grid.jsonl`.

## 1. A product lemma

Write \(D=\mathrm{GL}_n^\epsilon(q)\), meaning \(\mathrm{GL}_n(q)\) for \(\epsilon=1\) and the full isometry group \(\mathrm{GU}_n(q)\) of a Hermitian form for \(\epsilon=-1\). Write \(S=\ker(\det:D\to C_{q-\epsilon})\) and \(p=\operatorname{char}\mathbb F_q\). Multiplicities of eigenvalues always refer to the algebraic closure.

**Lemma.** Let \(x,y\in S\) be semisimple. Suppose every eigenvalue of either has multiplicity at most \(n/2\), and at least one has three or more distinct eigenvalues. For every regular semisimple \(z\in S\), the number of pairs
\[
 (X,Y)\in x^D\times y^D,\qquad XY=z
\]
is prime to \(p\).

The point is to separate the Steinberg twists from *all* other summands in the class multiplication formula. We first give the numerical inequality that makes this possible.

### 1.1. Distributing multiplicities

For a list \(m\) put \(B(m)=\sum_i\binom{m_i}{2}\), and use the same notation for all entries of a matrix. Let \(w\) be a nonnegative integer matrix of total sum \(n\), with row sums \(m_i\le n/2\) and positive column sums \(c_j\). Then
\[
 2(B(m)-B(w))\ \le\ \binom n2-B(c). \tag{1}
\]
If there are at least two columns and at least three positive rows, the inequality is strict.

For a single column \(u\), let \(v=m-u\), with sums \(a,b\) respectively. We need \(2u\cdot v\le ab\). This is immediate if either vector is zero. If \(2u_i>a\) for some \(i\), the cap implies \(2v_i<b\). Then
\[
 2u\cdot v-ab\le 2(u_iv_i+(a-u_i)(b-v_i))-ab
   =(2u_i-a)(2v_i-b)<0 .
\]
The case of a heavy entry in \(v\) is symmetric. Otherwise \(2u_i\le a\) and \(2v_i\le b\) everywhere. Summing \(2u_iv_i\le av_i\) proves the result. When \(ab>0\), equality in this and the symmetric estimate forces identical supports of size two, with both vectors split equally. Sum over columns and divide by two to get (1). This is `SylowTransport.transport`.

### 1.2. Character input and the valuation bound

Fix a valuation \(v\) above \(p\) on an algebraic closure of the rationals, normalized by \(v(q)=1\), with \(v(0)=+\infty\). We record the character-theory steps in detail to specify the signs and the scope of the induction used below. For the parametrization, tori, centralizers and formulas see [Lewis and Vinroot, §§1.8–1.10, equation (1.6) and Proposition 1.9](https://arxiv.org/pdf/2509.02725). Signs of modulus one can be discarded in the valuation estimates.

* An irreducible character \(\chi\) has a list of labels \((d_i,\lambda_i,\theta_i)\), with \(d_i\) the orbit length of the character parameter, \(\lambda_i\) a partition of \(m_i'\), and \(\sum_i d_i m_i'=n\). Let \(c\) consist of the **column lengths** of each \(\lambda_i\), each list repeated \(d_i\) times. By the degree formula
\[
 v(\chi(1))=\sum_i d_i\sum_j(j-1)(\lambda_i)_j=B(c).
\]
Indeed all factors \((\epsilon q)^a-1\) for \(a>0\) are units. Lusztig induction between rational Levi subgroups adds only a prime-to-\(p\) degree factor up to sign.

* For an \(F\)-stable Levi with finite group \(L\) inside \(D\), and a class function \(f\) on \(L\), the value \(R_L^D(f)(h)\) at semisimple \(h\) is a sum over the \(L\)-classes of \(t\in L\cap h^D\) of
\[
 \pm\frac{|C_D(h)|_{p'}}{|C_L(t)|_{p'}} f(t). \tag{2}
\]
Here \(p'\) denotes the part prime to \(p\). Indeed by adjunction in [Digne and Michel, Proposition 5.1](https://msp.org/pjm/2015/279-1/pjm-v279-n1-p10-p.pdf), \(\mathrm{St}_D R_L^D(f)=\pm\mathrm{Ind}_L^D(\mathrm{St}_L f)\). Ordinary induction gives a factor \(|C_D(h)|/|C_L(t)|\) per class. Cancel the Steinberg values \(\pm |C(h)|_p\). This works for non-split rational Levis as well.

* Up to sign, each primary factor is induced from \(\mathrm{GL}_{m_i'}^{\epsilon^{d_i}}(q^{d_i})\) with a determinant twist of the unipotent character labelled by \(\lambda_i\). To see this directly in (1.6) of Lewis and Vinroot, expand that unipotent character in torus characters. The torus of type \(\gamma\) over the extension becomes type \(d_i\gamma\) in the ambient group. The determinant twist restricts on its factors by the norm maps in (1.6). Transitivity of Lusztig induction gives exactly the primary sum up to its global sign. For multiple parameters use [the two-Levi calculation](type_A_induction.md), which proves the combination, the completeness of the resulting list and the integral triangular expansion below.

* In each such factor, the unipotent character for \(\lambda\) is an **integral** linear combination of Lusztig inductions of products of Steinberg characters on ordinary block Levis. The block sizes are partitions \(\mu\) dominating \(\lambda'\), the transpose of \(\lambda\). Here is the triangularity argument. Under the signed unipotent parametrization by the symmetric group, induction on these blocks corresponds to symmetric-group induction. This follows by expanding (1.6) for the trivial parameter, using that block torus types concatenate and induction is transitive. Equivalently the coefficients on a torus of type \(\gamma\) are the symmetric character values divided by \(z_\gamma=|C_{\mathfrak S_m}(\gamma)|\), exactly the ordinary induction formula when cycles are distributed among the blocks. The sign representation corresponds up to sign to Steinberg. Inducing the product of the block sign representations is the sign twist of the Young permutation character. By Young's rule its constituents are indexed by \(\nu'\) with \(\nu\) dominating \(\mu\), and the diagonal coefficient is one. Inverting this integral unitriangular matrix proves the assertion. The determinant twist distributes over the blocks. This argument avoids estimating a torus expansion termwise across denominators divisible by \(p\).

Consequently, on expanding \(\chi(h)\) by (2), every nonzero term is a unit times a product of Steinberg values, with integer coefficients. A factor on a block of size \(l\) over \(q^d\), with eigenvalue multiplicities \(b_k\), contributes valuation \(d\sum_k\binom{b_k}2\). This follows from the general linear and unitary centralizer orders, grouping eigenvalues into Frobenius orbits. Over the algebraic closure the block occurs in \(d\) copies, related by the \(q\)-power map in the linear case or the inverse \(q\)-power map in the unitary case. Their multiplicity lists are permutations of one another, allowing for zeros.

Use these individual copies as columns of \(w\), with rows indexed by the eigenvalues of \(h\). The row sums are precisely its multiplicities \(m(h)\). The column sums \(c'\) satisfy \(B(c')\ge B(c)\) by dominance and convexity. The product of Steinberg values has valuation \(B(w)\). Applying (1) proves
\[
 v(\chi(h))\ \ge\ B(m(h))-\tfrac12\left(\binom n2-B(c)\right). \tag{3}
\]
When \(c\) has at least two columns and \(h\) has at least three distinct eigenvalues under the cap, the inequality is strict. Indeed (1) is strict if \(c'\) has at least two columns. If it has only one, then \(B(c')>B(c)\). A finite sum preserves this strict lower bound, including when it vanishes.

### 1.3. Class multiplication

The number in the lemma is
\[
 \frac{|D|}{|C_D(x)|\,|C_D(y)|}
 \sum_{\chi\in\operatorname{Irr}(D)}
 \frac{\chi(x)\chi(y)\overline{\chi(z)}}{\chi(1)}. \tag{4}
\]
The prefactor has valuation \(\binom n2-B(m(x))-B(m(y))\). By (3) every term after multiplication by the prefactor has strictly positive valuation when \(c\) has at least two columns. The value at \(z\) is an algebraic integer. A single column means precisely a Steinberg character twisted by a determinant character. All \(q-\epsilon\) twists give the same contribution since the three determinants are one. Each is a unit after including the prefactor, as \(z\) is regular semisimple and has Steinberg value \(\pm1\). Their sum is a unit, proving the lemma.


## 2. Applying the lemma to Sylow generation

**Claim for type A.** For every simple projective special linear or projective special unitary group, every pair in the question works.

By [Burness–Guralnick, Corollary 2 and Remark 1(b)](https://arxiv.org/pdf/2204.04311) we can take the two primes \(r,s\) to be odd and different from \(p\). We will construct prime-power subgroups in the special group \(S\). They can be extended to Sylow subgroups there. Passing to a quotient takes a Sylow subgroup onto a Sylow subgroup, so it suffices that the group generated maps onto \(S/Z(S)\).

**Finite cases used below.** We set aside the following cases in the replayed grid. The bounds on \(q\) are inclusive and only prime powers giving simple groups are meant.

| Family | Dimension | Field parameters set aside |
|---|---:|---|
| Linear | 2 | \(q\le 32\) |
| Both | 3 | \(q\le 17\) |
| Both | 4 | \(q\le 5\) |
| Both | 5, 6, 7 | \(q=2\) |

Here and below, the Singer overgroup results are [On derangements in simple permutation groups, §5, (5.6)–(5.7)](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-derangements-in-simple-permutation-groups/789C0F1DA9E6D0C08D9C930CFA5771AD), using Bereczky and Breuer–Guralnick–Kantor.

### 2.1. Dimension two

For \(\mathrm{PSL}_2(q)\) use a nonsplit torus of order \(l=(q+1)/\gcd(2,q-1)\). Only its dihedral normalizer is maximal over a generator. Choose classes of elements of orders \(r,s\). These are regular semisimple, and each class meets the torus at most twice, since the eigenvalue ratio determines a conjugate up to inversion in that torus. Thus at most four products inside the torus need avoidance. There are more than four generators since \(l>12\) and the integers with \(\varphi(l)\le4\) are \(1,2,3,4,5,6,8,10,12\). Choose a generator avoiding them. By [Gow's product theorem, as recalled by Guralnick and Malle, §1](https://arxiv.org/pdf/1009.6183), it is a product from the two classes. Both factors have odd order, so in the dihedral normalizer both would lie in the torus. Hence these factors generate. The abstract implication for the two intersections and the overgroup condition is also proved in `Referee.torusAvoidance` in [AuditCore.lean](AuditCore.lean).

### 2.2. Choosing the classes in dimension at least three

Put \(Q=\epsilon q\). For \(r\) set \(e_r=\operatorname{ord}_r(Q)\le n\), by the group order. Choose a primitive \(r\)-th root \(\alpha\). Semisimple classes in \(D\) are described by multisets stable under the \(Q\)-power map. A single orbit of length \(e_r\) occurs on a nondegenerate block in the unitary case. This also follows from the torus of type \((e_r)\) and the semisimple parametrization in [Lewis and Vinroot, §1](https://arxiv.org/pdf/2509.02725).

* If \(e=e_r>1\), take \(t=\lceil n/(2e)\rceil\) copies of the orbit of \(\alpha\) and \(c=n-te\) eigenvalues one. The orbit product is one since \(1+Q+\cdots+Q^{e-1}\equiv0\bmod r\). Also \(te\le n\), \(c\le n/2\), \(t\le n/2\). When \(e=2\), \(c>0\) for \(n\ge3\). When \(e=b<n\) divides \(n\), \(c=b\lfloor (n/b)/2\rfloor\ge b\).
* If \(e_r=1\), take \(\alpha,\alpha^{-1}\) each \(t=\lceil n/4\rceil\) times, and one \(n-2t\) times. For odd unitary dimension with \(q=2,\ 3\mid n,\ n\ge9\), increase \(t\) by one if it is divisible by three. The adjusted \(t\) still satisfies \(t\le(n-1)/2\).

This gives \(x\in S\) of order \(r\), and similarly \(y\) of order \(s\). Both have at least three distinct eigenvalues and satisfy the cap. We give separate choices for two cases below.

### 2.3. Even unitary dimension

Here \(n\ge4\) is even. On a nondegenerate \((n-1)\)-space take a generator of the cyclic torus of order \(q^{n-1}+1\) and on its orthogonal line take the inverse determinant. This gives a regular semisimple \(z\in S\) whose line eigenvalue has order \(q+1\). Indeed the determinant on the odd-dimensional torus is the field norm and is onto the norm-one scalars. The long block is irreducible over \(\mathbb F_{q^2}\), hence there is just one invariant line \(L\).

Put \(e=2(n-1)\) and \(q=p^a\). Zsigmondy gives a prime \(\ell\) with \(\operatorname{ord}_\ell(p)=ae\) outside \((n,q)=(4,2)\). Then \(\operatorname{ord}_\ell(q)=e\), so \(\ell\mid q^{n-1}+1\) and \(\ell\nmid q+1\). Apply [Guralnick–Malle, Lemma 2.6](https://arxiv.org/pdf/1005.3756) to \(z^{|z|/\ell}\) of order \(\ell\). Its long block is still irreducible since \(\operatorname{ord}_\ell(q^2)=n-1\). Its only invariant line is \(L\). Every maximal overgroup of \(z\) in \(S\) therefore stabilizes \(L\), since the grid also covers the exceptions \((6,2),(4,3),(4,5)\).

When \(q\) is odd the two odd-order factors furnished by the product lemma cannot both stabilize \(L\), since their eigenvalues on \(L\) would have product of odd order. When \(q\) is even, simultaneous stabilization implies that at least one of \(r,s\) divides \(q+1\). If neither does, we are done. Otherwise place such a prime on the first side, say \(r\), and **before** using the product lemma change \(x\) to have just \(\alpha,\alpha^{-1}\), each with multiplicity \(n/2\). The second factor still has at least three distinct eigenvalues.

If both resulting factors \(X,Y\) stabilize \(L\), one of the two nondegenerate eigenspaces of \(X\) contains \(L\). We can add an order-\(r\) element commuting with \(X\) and moving \(L\). In that eigenspace take an orthonormal basis in which \(L\) is spanned by a vector with at least two nonzero coordinates. For \(q>2\) such a nonsingular vector exists already in two coordinates, by surjectivity of the norm and a choice of two nonzero norms with nonzero sum. For \(q=2\) we have \(n\ge8\) and three coordinates equal to one work. Unitary isometries are transitive on nonsingular lines by orthogonal completion. Use diagonal entries \(\alpha,\alpha^{-1}\) on two such coordinates and one elsewhere. Together with \(X\) this generates an abelian \(r\)-group. Its join with \(\langle Y\rangle\) contains \(z\) and escapes the only possible maximal overgroup.

### 2.4. Linear groups and odd-dimensional unitary groups

Now \(n\ge3\), and \(n\) is odd if \(\epsilon=-1\). Set
\[
 l=\frac{q^n-\epsilon^n}{q-\epsilon}.
\]
Take the irreducible cyclic torus of \(D\) and intersect it with \(S\) to get \(T\) of order \(l\). Let \(z\) be a generator, allowing a choice of generator below. In the linear case the whole torus acts by field multiplication on \(\mathbb F_{q^n}\). In the unitary case it acts by multiplication by the elements of order dividing \(q^n+1\) on \(\mathbb F_{q^{2n}}\), with Hermitian form given by the trace of \(u v^{q^n}\) to \(\mathbb F_{q^2}\). The determinant is onto the appropriate scalar group. For irreducibility, in the linear case \(l>q^{n/2}-1\) excludes every proper subfield over the base. In odd unitary dimension every such subfield has order at most \(q^{2n/3}\). For \(n\ge5\) we have \(l>q^{2n/3}-1\), using \(l\ge q^{n-1}(1-1/q)\) for \(n\ge7\) and for \(n=5,q\ge3\), and \(l=11\) at \(n=5,q=2\). For \(n=3\) the only proper field over the base is the base itself, and its intersection with the norm-one torus has order \(q+1<l\) in the range used. Thus \(z\) is an irreducible Singer element and its image a projective Singer element.

For every prime \(b\mid n\), let \(E_b\) be the subfield of degree \(b\) over the base field of the natural representation, \(\mathbb F_q\) or \(\mathbb F_{q^2}\). The field structure gives the extension subgroup of degree \(b\), with \(E_b\)-linear part of type \(\mathrm{GL}_{n/b}^{\epsilon}(q^b)\) intersected with \(S\), and semilinear quotient of order dividing \(b\). In the unitary case use the corresponding trace form to \(E_b\). The element \(z\) is linear over each \(E_b\). By the cited Singer overgroup list and uniqueness for each \(b\), these normalizers, modulo the center, account for every maximal overgroup of the image of \(z\). In particular, it is the field structure just exhibited that can be used for each \(b\).

The determinant over \(E_b\) of \(z\) has order
\[
 l_b=\frac{q^b-\epsilon^b}{q-\epsilon}.
\]
For the linear case the norm exponent is \(l/l_b\). For the unitary case it is \((l/l_b)(q^n-1)/(q^b-1)\), and the second factor is one modulo \(q^b+1\) because \(n/b\) is odd.

Apply the product lemma to obtain \(XY=z\), with \(X,Y\) conjugates in \(D\) of the chosen \(x,y\). Consider a possible extension overgroup containing both.

**Nonlinear action on the extension field.** If either factor acts nontrivially on \(E_b\), both must do so, because their product is linear. Thus \(r=s=b\). If \(b<n\), put \(m=n/b\ge2\) and \(e=\operatorname{ord}_b(Q)\mid b-1\). No such normalizer contains a Sylow \(b\)-subgroup of \(S\). Indeed for \(e>1\) the elementary abelian \(b\)-rank in \(S\) is at least \(\lfloor n/e\rfloor\) by independent orbit blocks. In the normalizer it is at most \(1+\lfloor m/e\rfloor\). The rank bound in its linear part follows by simultaneous diagonalization. Nontrivial weights of an elementary abelian group come in orbits of length \(e\) under \(Q^b\), each spanning just one dimension of the character group, and all weights together must span by faithfulness. In the unitary case the orbit assertion follows by the Hermitian identification with the Frobenius-twisted dual. The cyclic semilinear quotient can add at most one. Now \(\lfloor mb/e\rfloor\ge m+\lfloor m/e\rfloor\). For \(e=1\) the bounds are \(n-1\) versus \(1+m\), also strict. Extension to full Sylows in \(S\) therefore handles these cases. The case \(n=b=r=s\) is treated in §2.5.

**Both factors linear, \(b<n\).** Their determinants show \(l_b\mid\operatorname{lcm}(r,s)\). If \(b=2\) this is possible only in the linear case with \(q\) even, and every prime divisor of \(q+1\) then has order two for \(q\). For odd \(b\), \(l_b\) is the absolute value of \(1+Q+\cdots+Q^{b-1}\). A prime divisor whose order for \(Q\) is not \(b\) must be \(b\) itself with \(Q\equiv1\bmod b\), and then its valuation in \(l_b\) is exactly one by the binomial expansion. We have \(l_b>b\), except in the unitary case \(q=2,b=3\), where \(l_b=3\). In that exception one of the primes is three, and its factor has a nontrivial scalar eigenvalue of multiplicity \(t\) not divisible by three by §2.2. Such an eigenspace cannot be \(E_3\)-linear.

In all other possible cases, at least one side, say \(X\), has \(e_r=b\). Its fixed space \(W\) has dimension \(c\ge b\) and is \(E_b\)-linear. It is complemented by \(\operatorname{im}(X-1)\), orthogonally in the unitary case. We add an order-\(r\) element \(u\) on \(W\), trivial on this complement, that fails to be \(E_b\)-linear. Since \(r\ne b\), it cannot be semilinear either.

* For \(c>b\), take a base-field \(b\)-space \(B\subset W\) that is not an \(E_b\)-line. Use one irreducible orbit block on \(B\) and identity on a complement, so \(\operatorname{im}(u-1)=B\). In the unitary case \(b\) is odd, so this block is irreducible over the base field \(\mathbb F_{q^2}\). The space \(W\) is nondegenerate also for the extension form, since its restriction of scalars is nondegenerate. Choose two orthogonal nonsingular \(E_b\)-lines. The span of \(b-1\) base-field orthonormal vectors from the first and one from the second is nondegenerate and is not \(E_b\)-linear.
* For \(c=b\), the class of the irreducible block in the full group on \(W\) has size \(|\mathrm{GL}_b^\epsilon(q)|/(q^b-\epsilon^b)>b\), by the order formula. The sole exception for these parameters is linear \(b=q=2\), where \(c=b\) only occurs here for \(n=4,6\), already covered. At most \(b\) class members act by field multiplication, by the eigenvalue list. Choose another one.

The element \(u\) has determinant one and commutes with \(X\). It thus enlarges the first side to an abelian \(r\)-group. There is no compatibility issue across different \(b\), since each side can be assigned only its own single value \(e_r\) or \(e_s\). Enlarge the resulting two subgroups to Sylows in \(S\). The product \(z\) is retained, and every extension overgroup with \(b<n\) has been excluded.

**Both factors linear, \(b=n\) prime.** In this case both must be in \(T\). As a field multiplication of prime order in \(T\) is scalar or has full degree, our nonscalar factors must have \(e_r=e_s=n\) (the unitary torus has eigenvalues in a single \(Q\)-orbit for a nonscalar element). If \(n\mid l\), the two orders prime to \(n\) cannot generate a product of order \(l\) in \(T\). Otherwise each prime divisor of \(l\) is one modulo \(2n\) by the geometric sum argument, since \(n\) is odd. If \(l\) is composite, \(\varphi(l)\ge(2n)^2\), including the prime-power case. If \(l\) is prime, \(\varphi(l)=l-1>n^2\) in the stated range. Indeed the smaller unitary expression is at least \(q^{n-1}(1-1/q)\), and one checks \(n=3,q\ge19\), \(n\ge5,q\ge3\), and \(n\ge11,q=2\) at the left endpoints and then by growth. Each \(D\)-class meets \(T\) in at most \(n\) elements, as seen from the eigenvalues. Thus before applying the product lemma we can choose a generator outside the at most \(n^2\) products in \(T\).


### 2.5. The remaining prime-dimensional case

Suppose \(r=s=n\) is an odd prime distinct from \(p\). Use for both classes the permutation matrix \(x\) of an \(n\)-cycle in an orthonormal basis in the unitary case, or the standard basis in the linear case. This matrix has determinant one, order \(n\) and distinct eigenvalues, including one. The only possible maximal overgroup of the projective Singer element lifts to a subgroup of size at most \(nl\), since the linear part is \(T\). With \(z\) fixed, \(X\) determines \(Y\). We show that (4) exceeds \(nl\).

By [the two-Levi argument](type_A_induction.md) and the full-cycle character rule, only primary hooks contribute on an irreducible \(z\). The orbit length \(d=n\) gives zero at \(x\) by (2), since multiplication by a field element cannot have a one-dimensional fixed space on this one-dimensional extension space. Thus only determinant twists of unipotent hooks \(H_k\) labelled by \((n-k,1^k)\), \(0\le k<n\), remain. On regular semisimple elements these values, up to signs, are the symmetric group character values on the torus type. This follows also from the torus expansion (1.6), since a regular element lies in a unique algebraic maximal torus, with rational Weyl group of order \(z_\gamma\) for type \(\gamma\). Hence
\[
 |H_k(z)|=1,\qquad |H_k(x)|\le\binom{n-1}{k}.
\]
The hook degree formula gives
\[
 H_k(1)=q^{k(k+1)/2}
 \left|\prod_{i=1}^{k}\frac{Q^{n-i}-1}{Q^i-1}\right|
 \ \ge\ \tfrac13 q^{k(n-1)-\binom{k}{2}} .
\]
For \(Q=q\) the leftover factor after removing powers of \(q\) is at least one, by pairing the sorted numerator and denominator exponents. For \(Q=-q\), it is at least
\(\prod_{j\ge1}(1-2^{-2j})/\prod_{j\ge1}(1+2^{-(2j-1)})\ge (2/3)\exp(-2/3)>1/3\).

After factoring out the \(q-\epsilon\) equal twists, the \(k=0\) summand in the character sum is one. The absolute sum of the others is at most \(3\sum_{k=1}^{n-1} B_k\) where
\[
 B_k=\binom{n-1}k^2 q^{-k(n-1)+\binom k2}.
\]
Here \(B_1\le16/81\) for \(n=3,q\ge19\), \(n\ge5,q\ge3\), or \(n\ge11,q=2\). For \(k\ge1\) the ratio \(B_{k+1}/B_k\) is at most \(9/32\), since \(a^2/2^a\le9/8\) for positive integers \(a=n-1-k\), and \((k+1)^2\ge4\). The normalized sum therefore exceeds \(1-3(16/81)(32/23)>1/6\).

Now \(|C_D(x)|\le(q+1)^n\) by the torus orders and \(|D|>q^{n^2}/4\) by the order formula. For the latter, the first two factors at \(q=2\) give \(3/8\) in the linear case and the remaining product is at least \(1-\sum_{i\ge3}2^{-i}=3/4\). Thus (4) exceeds
\[
 \frac{(q-\epsilon)q^{n^2}}{24(q+1)^{2n}}>nl.
\]
For the last inequality, when \(n\ge5\) it suffices that
\(q^{(n-1)(n-2)}>96n(3/2)^{2n}\), using \(q-\epsilon\ge q/2\) and \(l\le2q^{n-1}\). This holds at \((5,3)\) and \((11,2)\) and the ratio of the two sides increases in \(n\) and in \(q\) in those ranges. When \(n=3,\ q\ge19\), use \(q-\epsilon\ge18q/19,\ q+1\le20q/19,\ l\le19q^2/18\). This finishes the case and the type A argument.

## 3. Scope of the checks

The argument relies on the cited structural results. Lean covers the combinatorial inequality. The executable check `class_products.py` tests the lemma separately by direct class multiplication in five groups. The arithmetic check `audit.py` covers numerical margins and the finite exceptions used in the proof. Neither finite test establishes the general character-theory statements. The proof uses features specific to type A, in particular the expansion by ordinary symmetric group partitions. An extension of (3) to the other root systems has not been established here.
