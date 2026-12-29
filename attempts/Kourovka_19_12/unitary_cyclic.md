# Products of two cyclic classes in finite unitary groups

**Round 5 paper argument for review.** Write \(U_N=U_N(q)\) for the **full** isometry group over \(k=\mathbb F_{q^2}\), \(\Omega=\{a\in k^\times:a^{q+1}=1\}\), and
\(s(D)=N-\max_\alpha\dim\ker(D-\alpha I)\) over the algebraic closure. Cyclic means that the minimal polynomial has degree \(N\), allowing repeated roots.

**Claim.** There exists an absolute \(N_0\) such that for \(N\ge N_0\), all prime powers \(q\), cyclic \(x,y\in U_N\) and \(D\in U_N\),
\[
       s(D)\ge2,\quad \det x\det D=\det y
       \quad\Longrightarrow\quad y\in x^{U_N}D^{U_N}.                  \tag{1}
\]
Thus the product of *any* two cyclic full classes contains every element of compatible determinant and support at least two in this range. We do not assert this for prescribed special-unitary halves. Section 6 treats a useful coprime case of support one without a dimension threshold.

There are two issues with a direct absolute character sum. For growing but sublinear support one needs bounds uniform in the level. For bounded support even the sign of the leading character ratio matters. We calculate the joint contribution of all the low levels. The result is a product over the irreducible factors in the unitary sense, bounded away from zero even at support two.

## 1. Characteristic map and size estimates

We use [Thiem and Vinroot, *On the characteristic map of finite unitary groups*](https://arxiv.org/pdf/math/0511220), abbreviated TV, specifically §§2–3, Proposition 4.1, (4.4), (4.8), Corollary 4.3 and Theorem 5.1. We spell out the conventions since diagram transposition would change the argument. The **primes** \(p\) in this note are the orbits of \(\alpha\mapsto\alpha^{-q}\) on nonzero roots, represented by their monic polynomials. A prime is an irreducible over \(k\) or the product of a pair of distinct dual irreducibles. Write \(d_p=\deg p\). Their products are precisely the monic self-dual polynomials with nonzero constant. There are \((q+1)q^{a-1}\) such polynomials of degree \(a>0\), with \(q^{a-1}\) for each determinant \((-1)^a P(0)\in\Omega\), by pairing coefficients. Both these orbits and the dual orbits \(\phi\) indexing characters have
\[
             \sum_{d_p\mid a}d_p=q^a-(-1)^a,\qquad
             \sum_{d_\phi\mid a}d_\phi=q^a-(-1)^a.                     \tag{2}
\]
For the second identity see TV (5.8). A full class has a partition at each prime. For a cyclic class its partition is one row of length the exponent. For a class \(X\) let \(a_X=|C_{U_N}(X)|\). In terms of column lengths \(b_{p,i}\) and numbers \(m_{p,l}\) of parts of size \(l\),
\[
 a_X=q^{\sum_p d_p\sum_i b_{p,i}^2}
       \prod_{p,l}\prod_{i=1}^{m_{p,l}}(1-(-q)^{-d_p i}).             \tag{3}
\]

Identify class functions of all degrees with the graded characteristic algebra, writing \(\pi_X\) for a class indicator. Its norm squared is \(1/a_X\). The product \(\star\) on indicators has structure constants given prime by prime by the ordinary submodule Hall polynomials evaluated at \((-q)^{d_p}\). In particular on a cyclic output the only terms are splittings of its polynomial into two monic self-dual factors, each with coefficient 1. A cyclic primary module has exactly one submodule of each possible length, with cyclic quotient, over every residue field. This proves the assertion as a polynomial identity.

In the character alphabets the orthonormal basis \(S_\lambda=\prod_\phi s_{\lambda(\phi)}\) is the signed irreducible basis, one diagram per orbit of weight \(d_\phi\) per box. For total weight \(N\), put \(n(\lambda)=\sum_\phi d_\phi\sum_i(i-1)\lambda(\phi)_i\). Then
\[
 \chi_\lambda=(-1)^{\lfloor N/2\rfloor+n(\lambda)} S_\lambda,\qquad
 \chi_\lambda(1)=
 q^{\binom N2-n(\lambda)}
 \frac{\prod_{a=1}^N(1-(-q)^{-a})}
      {\prod_{\square\in\lambda}(1-(-q)^{-h(\square)})}.             \tag{4}
\]
Here \(h\) is the ordinary hook length times the orbit degree. In particular a column of height \(b\) at the trivial character orbit represents the trivial character of \(U_b\). More explicitly, the series of these elementary symmetric functions, by TV (4.4), is
\[
             E=\sum_{b\ge0}e_b(\mathbf1)
              =\exp\left(\sum_{p,m\ge1} p_m(X_p)/m\right).             \tag{5}
\]
In sums over \(p,m\) the index \(p\) runs over primes and \(m\) over positive integers. Here \(X_p\) is the class alphabet and \(p_m\) a power sum. The signs \((-1)^{a-1}\) in the elementary generating function and in (4.4) cancel and each orbit contributes \(d_p\) times. Specializing each \(X_p\) to a single variable extracts exactly cyclic values, since a Hall–Littlewood polynomial with more than one row vanishes there and the normalization of a row is 1. Thus these degree-one characters have value 1 on all cyclic classes. More generally (5) equals the sum of **all** class indicators by the one-alphabet identity
\(\sum_{\nu} t^{n(\nu)}P_\nu(X;t)=\prod_i(1-X_i)^{-1}\).
This identity follows from Hall–Littlewood Cauchy with the second alphabet \(1,t,t^2,\dots\), using \(Q_\nu(1,t,\ldots;t)=t^{n(\nu)}\), or by the finite principal specialization and a limit. The parameter is \(t=(-q)^{-d_p}\).

More generally \(e_b(\phi)\) for \(d_\phi=1\) is \(\psi_\phi\circ\det\) for the corresponding character of \(\Omega\). In (5) the term \(p_m(X_p)\) acquires the factor \(\psi_\phi(\Delta(p))^m\), with \(\Delta(p)\) the product of the roots. Indeed the extension of the degree-one character to the fixed group of the \(a\)-th Frobenius uses the norm with exponent \(\sum_{i=0}^{a-1}(-q)^i\) in TV §2. Equivalently one may verify this step on the tori in (4.4). Multiplication of class functions pointwise by a determinant character is an isometric algebra automorphism for \(\star\), since the contributing determinants multiply.

Let \(H\) be the largest **unweighted column height** anywhere in \(\lambda\), \(j=N-H\). Then \(n(\lambda)\le N(H-1)/2\). For large \(N\) and \(j>0\),
\[
                             \chi_\lambda(1)\ge q^{Nj/4}.             \tag{6}
\]
Indeed for \(j\ge N/2\) the logarithmic loss in the product in (4) is \(O(N)\) to base \(q\). For \(j<N/2\) the long column is in a degree-one orbit and its hook lengths are distinct, so its product is bounded above by an absolute constant. There are just \(j\) remaining boxes. The loss is \(O(j+1)\). At \(j=0\) one gets the \(q+1\) linear characters. For \(j<N/2\) there are at most \((q+1)q^{O(j)}\) labels, by deleting the long column. Indeed the number of labels of weight \(i\) is at most
\(p(i)(1+1/q)^{\sqrt{2i}}q^i\) for \(i\ge1\), with \(p(i)\) the partition number. To see this count full classes instead. The descending invariant factors are self-dual and their successive monic quotients of positive degree number at most \(\sqrt{2i}\), since the distinct factor degrees sum to at most \(i\). The quotient degrees telescope. The same count with \(q^m\) in place of \(q^i\) works at fixed largest factor degree \(m\). We use \(p(i)\le\exp(3\sqrt i)\).

## 2. Cyclic values with a long column

All \(q^{o(N)}\) factors below are uniform over fields. A self-dual polynomial of degree at most \(N\) has \(q^{o(N)}\) self-dual divisors. In fact for \(k\) distinct primes the product of the exponents plus one in each coordinate is at most \((1+N/k)^k\). For bounded \(q\), (2) gives \(k=o(N)\), and for \(q\to\infty\) one uses \(2^N\). The same argument bounds a fixed power of this product and a factor \(O(1)^k\). A cyclic class of degree \(i\le N\) therefore has centralizer at most \(q^{i+o(N)}\) by (3), and also at most \(q^{2i}\).

Fix an orbit \(\phi\) of degree \(d=1\) or 2. For a column of height \(h\) there, put \(b=N-dh\). For cyclic \(x\) the sum over diagrams whose **first** column at \(\phi\) has height exactly \(h\) satisfies
\[
            \sum_\lambda |S_\lambda(x)|^2\ \le\ q^{b+o(N)}.           \tag{7}
\]
For \(d=1\) and \(b\ge1\) there is also a bound \(q^{C b}\) with an absolute \(C\).

Here is a proof. For a remaining diagram \(\rho\) after deleting that column the column version of the Bernstein identity reads
\[
 S_{(h\,;\,\rho)}=
       \sum_{i\ge0}(-1)^i e_{h+i}(\phi)\,\big(h_i(\phi)^\perp S_\rho\big).   \tag{8}
\]
The semicolon means prefixing a column, and \(h_i\) denotes the complete symmetric function. This is the first-row expansion of Jacobi–Trudi after transposing at \(\phi\). The adjoint removes a horizontal strip of \(i\) boxes by Pieri. The product is in the characteristic algebra. For each \(i\le b/d\) the vector of evaluations of \(e_{h+i}(\phi) S_\nu\) at \(x\), indexed by \(\nu\) of weight \(b-di\), is a sum over divisors of that degree. Each summand is a scalar times a cyclic character column of squared norm at most \(q^{b-di+o(N)}\), by orthogonality. The scalar is a cyclic value of \(e_{h+i}(\phi)\), of absolute value 1 when \(d=1\).

For \(d=2\) the scalar is at most \(q^{o(N)}\). In the single-variable specialization of the exponential generating series for \(e_l(\phi)\), (4.4) of TV bounds the logarithm coefficientwise in absolute value by
\(\sum_{p,a:\ d_p\mid da} d_p z_p^{da/d_p}/a\), dropping the degree marker. For a fixed \(p\) the exponential of this majorant is
\((1-z_p^{d/g})^{-g}\), \(g=\gcd(d,d_p)\). Hence an exponent \(u\) costs at most \(u+1\), as required. Pieri addition on the index vectors has operator norm at most \(\max_{v\le b}p(v)\), since outside \(\phi\) the indices must agree and both row and column counts are bounded by this quantity. Summing the \(i\)'s proves (7). For \(d=1\) count the divisors of degree \(b-i\) instead by \(2q^{b-i}\), use \(q^{2(b-i)}\) for the centralizer bound and \(p(v)\le2^v\). This proves the absolute-constant version, without dependence on \(N\).

## 3. Growing support

We record a full-group character ratio estimate also needed in [the expansion argument](unitary_growth.md). For \(N\) sufficiently large and \(s=s(D)\to\infty\),
\[
          |\chi(D)|/\chi(1)\le \chi(1)^{-c s/N}                        \tag{9}
\]
for nonlinear characters and an absolute \(c>0\). [Larsen and Tiep, Theorem 5.5](https://arxiv.org/pdf/2403.09046#page=25) gives it on the special group. For the full group take a uniform conjugate \(D^z\). By (3), the class has size at least \(q^{Ns-O(N)}\), since every column has height at most \(N-s\). If \(s(D^{-1}D^z)<s/10\), the dominant eigenvalue lies in \(\Omega\) by uniqueness, and \(D^z\) differs from some scalar multiple of \(D\) by rank below \(s/10\). Factoring through a space of that dimension over \(k\) bounds their number by \((q+1)q^{4Ns/10}\). Thus the bad probability is at most \(q^{-Ns/3}\) for \(s\to\infty\). By Schur averaging, the squared character ratio in absolute value is the average of \(\chi(D^{-1}D^z)/\chi(1)\). All constituents on \(SU_N\) have degree at least \(\chi(1)/(q+1)\) by induction from the normal subgroup. This is at least \(\chi(1)^{1/2}\) for large \(N\) by (6). Apply the special-group bound off the exceptional event. Using \(\chi(1)\le q^{N^2}\) and (6) to absorb the factor 2 and take square roots gives (9).

Apply Frobenius to \(x,D,y^{-1}\). The normalized sum to prove positive is
\[
        \frac1{q+1}\sum_\lambda S_\lambda(x)\overline{S_\lambda(y)}
                                  \frac{\chi_\lambda(D)}{\chi_\lambda(1)}.       \tag{10}
\]
Its linear contribution is 1. For \(1\le j<N/2\), (6), (7) and Cauchy–Schwarz bound the absolute contribution at \(j\) by \(q^{Cj-csj/4}\). These sum to \(o(1)\). For \(j\ge N/2\) use the two full cyclic column norms and (6), (9), giving at most \(q^{N+o(N)-csN/8}=o(1)\). This proves (1) along every sequence of growing supports.

## 4. An estimate for bounded support by deleting the fixed space

Fix \(r\) and suppose \(s(D)=r\), \(N>2r\). Scale \(D\) to have dominant eigenvalue 1, and scale \(y\) by the same scalar. Let \(B\) be the weight-\(r\) label obtained by deleting the first column at the prime \(t-1\) of \(D\). It is the Jordan data of the quotient by the fixed space, so \(\det B=\det D\). It is a valid full unitary label, regardless of whether that quotient carries a nondegenerate induced form.

We claim uniformly in the diagrams and in \(q\), with \(j=N-H\),
\[
 \left|\frac{\chi_\lambda(D)}{\chi_\lambda(1)}\right|
                 \le N^{O_r(1)}q^{-rj+O_r(1)},                        \tag{11}
\]
and for \(j\le N/10\), with the long column at \(\phi\) necessarily of degree one,
\[
 \frac{\chi_\lambda(D)}{\chi_\lambda(1)}
  =\psi_\phi(\det D)(-q)^{-rj}
      + O\left(N^{O_r(1)}q^{-rj-N+2j+O_r(1)}\right).                  \tag{12}
\]

**The Hall identity.** In the characteristic algebra,
\[
 \pi_{I_{N-r}}\star\pi_B=\pi_D+\sum_{D'} c_{D'}\pi_{D'},             \tag{13}
\]
where \(r'=\operatorname{rank}(D'-I)<r\), all non-1 data are unchanged, and
\(|c_{D'}|\le q^{(N-r)(r-r')+O_r(1)}\). Indeed in the submodule count defining the Hall polynomials the submodule is a space of dimension \(N-r\) inside the kernel at 1. Equality of dimensions forces the entire kernel, uniquely, giving precisely \(D\). In smaller rank one can see the uniform coefficient bound as follows. Write \(K=\ker(D'-I)\), \(L=K\cap\operatorname{im}(D'-I)\), \(v=\dim L\le r'\). The quotient type depends just on the intersections of the subspace with the flag \(K\cap\operatorname{im}(D'-I)^i\), \(i\ge1\), by computing the ranks of powers on the 1-primary part. For an intersection of dimension \(u\) with \(L\), its count with prescribed flag data is a polynomial of bounded degree and coefficients depending only on \(r\), by successive choices of subspaces on flag quotients and lifts. For each fixed intersection the number of extensions over a formal residue field of size \(z\) is
\[
 {N-r'-v\brack N-r-u}_z\,z^{(N-r-u)(v-u)}.
\]
For feasible dimensions the Gaussian has complementary parameter at most \(r\), so the absolute value at \(z=-q\) is at most a constant depending on \(r\) times \(q\) to its degree, by the product formula. The total exponent here is \((N-r-u)(r-r')\). The polynomial count works over every residue field and hence at the Hall specialization. Only boundedly many types \(D'\) occur for fixed \(D,r\).

**Induction and degrees.** Expand (13) in signed Schur functions, or take its inner product with \(S_\lambda\). With \(c^\lambda_{\mu\nu}\) the product of Littlewood–Richardson numbers, the result is
\[
 \frac{S_\lambda(D)}{S_\lambda(1)}
   =\frac{a_D}{|U_{N-r}|\,a_B}
       \sum_{\|\mu\|=N-r,\ \|\nu\|=r} c^\lambda_{\mu\nu}
             \frac{S_\mu(1)}{S_\lambda(1)} S_\nu(B)
      -\sum_{D'} c_{D'}\frac{a_D}{a_{D'}}
                      \frac{S_\lambda(D')}{S_\lambda(1)}.            \tag{14}
\]
The \(c_{D'}\) are real integers. By (3) the first prefactor is
\(\prod_{i=1}^{m_1(D)}(1-(-q)^{-i})/\prod_{i=1}^{N-r}(1-(-q)^{-i})=1+O(q^{-N+O(r)})\), where \(m_1(D)\) counts the singleton 1-blocks. The lost column is of height \(N-r\) and all other columns agree with \(B\). Also \(a_D/a_{D'}\le q^{-2N(r-r')+O_r(1)}\).

A nonzero term removes boxes of total weight \(r\) from \(\lambda\). There are at most \(N^{O_r(1)}\) terms including multiplicities, since the removed boxes determine the possible orbits and the tableaux use at most \(r\) boxes. Each \(|S_\nu(B)|\le q^{O_r(1)}\). Formula (4) gives
\[
 \frac{\chi_\mu(1)}{\chi_\lambda(1)}
        \le q^{-Nr+\sum_{\text{removed boxes }(i,l,\phi)}d_\phi(i-1)+O_r(1)}
        \le q^{-rj+O_r(1)}.                                         \tag{15}
\]
For the uniform error in the exponent, delete one corner at a time. Only its row and column hooks change, and the positive hook lengths on each of them are distinct before and after. Their normalized products and reciprocals are bounded absolutely by convergence of \(\prod_{i\ge1}(1\pm 2^{-i})\). Starting at \(r=0\), the second sum in (14) costs at most \(N^{O_r(1)}q^{-rj-(N-j)(r-r')+O_r(1)}\) for each \(r'<r\), by induction. This proves (11) for all diagrams.

For \(j\le N/10\) a removal touching any box outside the long column loses at least \(N-2j-O_r(1)\) in the exponent in (15), since its row index is at most \(j\). The sole remaining term deletes the last \(r\) boxes of the long column and has \(\nu=(1^r)\) at \(\phi\), with coefficient 1. For these deletions the normalized hook product quotient in (15) is \(1+O_r(q^{-N+2j+O_r(1)})\). In detail the first-column rows with other boxes have indices at most \(j\), hence hooks at least \(N-2j-r\), distinct. Below them the hooks run through consecutive integers from 1, with just the largest \(r\) factors lost. Other columns have unchanged hooks. The degree exponent difference is exactly \(-rj\). The quotient of signs is \((-1)^{rj}\), since a pure column has positive sign in (4) and the change in \(n(\lambda)\) is \(\binom{N-j}{2}-\binom{N-j-r}{2}\). Finally \(S_\nu(B)=\psi_\phi(\det B)\), proving (12).

## 5. The main term including its cancellations

Let \(P_x,P_y\) be the cyclic polynomials. For a polynomial \(P\) put
\[
       F_P=\sum_{H\mid P} a_H\pi_H,\qquad V_P=E^{-1}F_P ,
\]
where \(H\) ranges over self-dual monic divisors, taken as **cyclic** classes, including the empty class of degree zero. Inverses and products are in the completed graded algebra. Write \(V_{P,j}\) for its component of weight \(j\), and use an inner product **linear in its first argument**. Then \(\langle S_\lambda,a_H\pi_H\rangle=S_\lambda(H)\). Set
\[
            K(t)=\sum_{j\ge0}\langle V_{P_y,j},V_{P_x,j}\rangle t^j.
\]
For \(j<N/2\) the coefficient is exactly the sum of
\(S_\lambda(x)\overline{S_\lambda(y)}\) over diagrams with a column of height \(N-j\) at the trivial orbit. In fact the remaining \(\rho\) in (8) ranges freely over weight \(j\). The cyclic Hall evaluation of (8) is
\(\langle S_\rho,\sum_i(-1)^i h_i(\mathbf1) F_{P_x,j-i}\rangle\) by adjointness, and \(\sum(-1)^ih_i=E^{-1}\). Apply Parseval. At any other degree-one \(\phi\) the sum is multiplied by \(\psi_\phi(\det x/\det y)\). To see this directly, the coefficient vector in the second argument acquires a factor \(\overline{\psi_\phi(\det x)}\) and the isometry of pointwise determinant twisting from §1. Indeed \(e_{N-j+i}(\phi)\) evaluates on the complementary factor, and the inverse elementary series at \(\phi\) is the twist of \(E^{-1}\). This argument does not require identifying twists on individual Schur labels.

For fixed \(r\ge2\), (10) is
\[
                              K((-q)^{-r})+o(1).                       \tag{16}
\]
Here are all the truncation estimates.

* Up to \(j\le N/10\) insert (12). The determinant phases cancel. The error by (7) is bounded by the sum of \(N^{O_r(1)} q^{-(r-1)j-N+2j+o(N)}\), which tends to zero.
* For \(j>N/10\) and \(H>2N/5\) the largest column is in an orbit of degree 1 or 2. Apply (7) with \(h=H\), so \(b=N-dH\le j\), and use (11). Even summing over all \(O(q^2)\) possible orbits, the absolute cost is \(N^{O_r(1)} q^{-(r-1)N/10+o(N)}\). For \(H\le2N/5\), (11) and full column orthogonality cost \(N^{O_r(1)}q^{N-3rN/5+o(N)}\). These estimates include the borderline \(r=2\).
* For all \(j\), the cyclic divisor sum has norm at degree \(l\le\min(N,j)\) at most \(q^{l/2+o(N)}\). In multiplying by \(h_{j-l}(\mathbf1)\) the same Pieri bound as in §2 costs at most \(\exp(3\sqrt j)\). Thus the absolute coefficient is at most \((j+1)^2\exp(6\sqrt j)q^{j+o(N)}\). The infinite tail \(j>N/10\) at the argument in (16) is \(o(1)\). All bounds are uniform in the two polynomials.

**Computing \(K\).** For a prime \(p\) write \(d=d_p,\ Q=q^d,\ \epsilon=(-1)^d,\ T=t^d\) and \(a,b\) for its multiplicities in \(P_x,P_y\). Let \(c_m=Q^m-\epsilon^m\). By TV (4.8) the power sums in this alphabet are orthogonal on monomials, with squared norm \(m/c_m\) on \(p_m\) and the usual factorial for repeated powers. The local generating series for cyclic evaluation vectors \(a_{p^i}\pi_{p^i}\) is
\(\exp(\sum_{m\ge1}c_m p_m(X_p) z^m/m)\).
Indeed pairing against it specializes this alphabet to one variable \(z\). Passing to partial sums inserts \(1/(1-z)\), and (5) inserts the inverse exponential with coefficients \(-1/m\). Pairing the two series, with formal multiplicity variables \(z,w\), gives
\[
 \frac{\exp\big(\sum_{m\ge1}(1/c_m-z^m-w^m+c_m z^mw^m)T^m/m\big)}
      {(1-z)(1-w)}
 =
 \exp\left(\sum_{m\ge1}\frac{T^m}{mc_m}\right)
 \frac{(1-Tz)(1-Tw)(1-\epsilon Tzw)}
      {(1-z)(1-w)(1-QTzw)}.
\]
This calculation is formal coefficientwise. The first exponentials over all primes multiply to \(1/(1-t)\) by (2), including primes absent from both polynomials. Thus
\[
 K(t)=\frac1{1-t}\prod_{p\mid P_x P_y}
       \sum_{k=0}^{\min(a,b)} v_k T^k u_{a-k}u_{b-k},                 \tag{17}
\]
where \(v_0=u_0=1,\ v_k=(Q-\epsilon)Q^{k-1},\ u_k=1-T\) for \(k>0\).

At \(t=(-q)^{-r}\), if \(T>0\), each sum is at least \((1-Q^{-r})^2\). If \(T<0\), \(r\ge3\) is odd and \(\epsilon=-1\). The terms alternate with decreasing magnitudes, since \(u_i\) decreases weakly as \(i\) goes **down** to 0, the first ratio is at most \((Q+1)Q^{-r}\le3/8\) and subsequent ratios at most \(Q^{1-r}\). The sum is at least \(1-(Q+1)Q^{-r}\). These lower bounds have product bounded below by an absolute positive constant. Indeed their logarithmic losses are \(O(q^{-2d})\), and at most \((q^d+1)/d\) primes have degree \(d\). The prefactor is also bounded below. This proves positivity in (16) for large \(N\). Every contrary sequence would have a subsequence of fixed support or of support tending to infinity. Sections 3–5 exclude both, proving (1).

## 6. Coprime cyclic polynomials and a rank-one ratio

For any two relatively prime self-dual monic \(P,Q\) of the same positive degree \(d\), there are unitary cyclic matrices \(A,Y\) of these polynomials with \(\operatorname{rank}(A^{-1}Y-I)=1\). The ratio is a homology if \(\beta=Q(0)/P(0)\ne1\), and a transvection otherwise. We include the transfer function as it is needed for the [small-input injection](unitary_growth.md).

Use the cyclic module \(k[t]/P\) with generator \(v=1\), \(A\) multiplication by \(t\). Choose \(c=\beta-1\) for \(\beta\ne1\), and any nonzero trace-zero \(c\) otherwise, so \(\bar c=-c/\beta\). Put
\[
       R(t)=\frac{1-Q(t)/P(t)}{c},\qquad u=(\beta-1)/c\in\{0,1\}.
\]
There is a unique linear functional \(f\) with
\(f((tI-A)^{-1}Av)=R(t)\): the first \(d\) coefficients at infinity give \(f(A^i v)\), \(1\le i\le d\), on a basis, and the denominators divide \(P\). Evaluation at 0 gives \(f(v)=u\). Self-duality gives
\(\overline{R(t^{-1})}=-u-R(t)\), with conjugation on coefficients only. Expanding at zero and infinity shows \(f(A^{-i}v)=\overline{f(A^iv)}\). Therefore \((A^iv,A^jv)=f(A^{i-j}v)\) gives a well-defined invariant Hermitian form linear in its first argument. Relations in the first variable vanish by linearity of \(f\), and in the second by symmetry. A nonzero radical would give the same transfer function on a smaller quotient, impossible since the reduced denominator has degree \(d\).

The map \(I+c v f\) is an isometry since \(c+\bar c+c\bar c u=0\). The determinant lemma gives \(Y=A(I+c v f)\) of polynomial \(Q\). It is cyclic because the successive iterates of \(v\) change triangularly from those for \(A\) (the first iterate is \(\beta Av\), and the leading coefficient stays \(\beta\)). This proves the assertion. All nonsingular finite-field Hermitian forms of the given dimension are equivalent. The rank-one type follows from its determinant and Jordan form.

**Scope of verification.** The character argument is mathematical, with the cited inputs. The [finite checks](check_unitary_kernel.py) compare (17) with a different coefficient calculation and check the fixed-space recurrence on small cases. The [matrix tests](check_unitary_matrices.py) exercise §6 and the rational substitution. Neither check establishes an effective value of \(N_0\).
