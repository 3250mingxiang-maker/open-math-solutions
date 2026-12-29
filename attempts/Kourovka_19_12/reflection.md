# The negative reflection multiplier in odd orthogonal groups

This closes the negative reflection case used in [the bounded-rank proof](bounded_rank.md). Fix rank \(r\ge2\), let \(q\) be odd and sufficiently large, and let \(V\) be a nondegenerate orthogonal space of dimension \(2r+1\) over \(\mathbb F_q\), with symmetric form \((\, ,\, )\). Write \(Q_0(v)=(v,v)\), and let \(\delta\) be the square class of the determinant of this form. Use
\[
        R_v(z)=z-2(v,z)v/Q_0(v),\qquad C=[-R_v]\text{ in }G=\Omega(V).
\]
The permitted \(v\) have \(Q_0(v)\) of square class \(\delta\). Indeed the spinor norm of \(-I\) is \(\delta\) by an orthogonal basis of reflections, and \(\Omega\) is the spinor kernel in \(\mathrm{SO}\). There is just one \(\Omega\)-orbit of these lines. Witt's lemma gives transitivity in \(\mathrm{SO}\), and the stabilizer contains elements of both spinor norms by taking two reflections in the perpendicular space. The same observation applies to any nondegenerate subspace of dimension at least two, which represents both nonzero square classes.

For source \(X\) let \(x\in X^{-1}\). Its neighbors are the classes of
\[
                               y=-xR_v.
\]
For the estimates of [§2 there](bounded_rank.md), the natural \(\mathrm{SO}\)-torus may be used. In odd characteristic the Lie algebra representation of \(\mathrm{SO}\) pulls back to the adjoint representation of \(\mathrm{Spin}\). Alternatively its weights on this torus are the roots and zero, as required by (2). The natural \(B_r\) torus coordinates \(t_i\) give eigenvalues \(1,t_i,t_i^{-1}\). The short coroot in direction \(i\) fills the corresponding coordinate torus. The semisimple parameters are still of bounded multiplicity and satisfy the same Frobenius conditions, since passage across the central isogeny costs at most a bounded factor.

Use the rational orthogonal decomposition
\[
                         V=U\perp W\perp D,
\]
where \(U,W\) are the generalized \(+1,-1\) spaces of \(x\) of dimensions \(u,w\), respectively. The other primary spaces together form \(D\). Thus \(u\) is odd, \(w\) is even. All assertions about multiplicities here refer to algebraic multiplicity unless stated otherwise.

## 1. Reservations

Reserve one neighbor for each source satisfying all of
\[
       w=0,\qquad u\ge3,\qquad x|_U=1+N,\quad N^2=0,\qquad
       x|_D\text{ has distinct eigenvalues}.                         \tag{R}
\]
The last condition allows \(D=0\). We show these reservations can be made injectively, all within the set
\[
    P=\{[y]:\ 1\text{ has multiplicity one in }y
                  \text{ and its line has norm class }\delta\}.
\]

Choose a vector \(v\in U\) of norm class \(\delta\). Then \(y|_D=-x|_D\). On \(U\) the space spanned by \(v,Nv\) is invariant under the product. Since \(N^*=-N\) and \(N^2=0\), its action there has eigenvalue \(+1\) on \(v+Nv/2\) and eigenvalue \(-1\) on \(Nv\) when nonzero. The induced action on the quotient is negative unipotent. The displayed eigenline has norm \(Q_0(v)\). Also
\[
             \operatorname{rank}((y+I)|_U)=\operatorname{rank}N+1.
\]
Indeed \(y+I=-N+2xv(v,\,\cdot\,)/Q_0(v)\) there. The vector \(xv\) is outside the totally isotropic image of \(N\), and the functional is nonzero on \(\ker N\) since \(v\notin(\ker N)^\perp=\operatorname{im}N\).

The output therefore recovers the characteristic polynomial on \(D\), \(u\) and \(\operatorname{rank}N\). These determine the original \(\mathrm{SO}\)-class. For this fact the semisimple part with its distinct non-\(\pm1\) eigenvalues has connected geometric centralizer \(\mathrm{SO}(U)\) times a torus and hence a single rational class by Lang–Steinberg. One can see connectedness directly from the paired eigenlines over the algebraic closure. On an odd orthogonal space \(1+N\) with \(N^2=0\) is determined by its rank. To see this take hyperbolic coordinates for \(\operatorname{im}N\) and its dual. The only nonzero block of \(N\) is a nonsingular skew matrix between them, unique up to congruence. An orthogonal conjugator may be adjusted to determinant one by the central \(-I\).

If \(D\ne0\), the class does not split in \(\Omega\). Indeed the centralizer contains the rational points of the maximal torus on \(D\) centralizing the regular semisimple restriction, acting trivially on \(U\). Its inverse image in \(\mathrm{Spin}(D)\) is a connected maximal torus mapping onto it with kernel \(\mu_2\). Their rational point counts are equal, as isogenous tori have equal orders (or apply Lang to the covering torus). The image has index two and is the intersection with the spinor kernel. This works also in dimension two. The spinor norm is unchanged on extending an isometry by the identity. Thus the centralizer in \(\mathrm{SO}(V)\) meets both cosets.

For \(D=0\) choose \(v\) **fixed by \(x\)**. This is possible because \(\ker N/\operatorname{im}N\) is nondegenerate of odd dimension and determinant class \(\delta\), the discarded hyperbolic part having even Witt index \(\operatorname{rank} N\). A one-dimensional quotient thus works as well. Now \(y\) has the unique positive line \(\mathbb F_qv\) and \(x=y(-R_v)\). Its \(\mathrm{SO}\)-centralizer is contained in that of \(x\). Hence if the source class splits, so does the output, and conjugating the chosen pair by an element of \(\mathrm{SO}\setminus\Omega\) gives a different partner for the other half. Here and below “positive line” means the \(+1\)-eigenspace. This proves the reservation assertion, including the identity source.

## 2. Avoiding all reserved outputs

For every other source we find many allowable parameters whose products lie outside \(P\). The crucial feature is positive density in a vector space of parameters, so that the *whole geometric image* for that parameter space can be used in the polynomial bound (1) of [bounded_rank.md](bounded_rank.md). We do not require any square-class condition at geometric points.

**Case \(w=0\).** Put \(A=(1+x^{-1})^{-1}\). The \(+1\) eigenspace of \(y\) is the line spanned by \(Av\), since \(A+A^*=I\) and \((v,Av)=Q_0(v)/2\). The two nondegenerate forms \(Q_0(v)\), \(Q_0(Av)\) are nonproportional outside (R). Otherwise \(A^*A=(2+x+x^{-1})^{-1}\) would be scalar, so \(x+x^{-1}=2I\) by the eigenvalue 1. This gives \((x-I)^2=0\) and (R).

For completeness two nonproportional nondegenerate quadratic forms \(f,g\) on a space of dimension \(l\ge3\) over an odd finite field take any prescribed pair of nonzero square classes on \((1/4+o(1))q^l\) vectors, uniformly for fixed \(l\). Use the quadratic character \(\chi\), extended by zero. Exclude the \(O(q^{l-1})\) zeros. The separate character averages tend to zero by diagonalization and the quadratic Gauss sum bound. For the product expand each character by
\[
                 \chi(a)=\tau^{-1}\sum_{s\ne0}\chi(s)\psi(sa),
           \qquad |\tau|=\sqrt q
\]
for a nontrivial additive character \(\psi\). All but at most \(l\) projective ratios \(s:t\) give full rank for \(sf+tg\), the others have rank at least one. A rank \(j\) quadratic exponential sum has absolute value \(q^{l-j/2}\) by diagonalization. Thus the normalized product average is \(O_l(q^{1-l/2}+q^{-1/2})\). This proves the claim. Apply it to require norm class \(\delta\) at \(v\) and the other class at \(Av\). We can use the whole vector space for the geometric calculation.

**Case \(w=2\).** Here \(x|_W=-I\) since a two-dimensional special orthogonal group is a torus. Choose the \(W\)-component \(v_W\) nonisotropic with its perpendicular line in \(W\) of norm class different from \(\delta\). This gives \(\gg q^2\) choices by the elementary binary norm count (the split plane has \(q-1\) vectors per nonzero norm and the other plane \(q+1\)). Choose the other component so \(Q_0(v)\) has class \(\delta\). There are \(\gg q^{2r-1}\) choices for each \(v_W\), since each nonzero value of a nondegenerate form in dimension \(l\ge3\) has \(q^{l-1}+O(q^{l/2})\) representations by the same additive character bound. That perpendicular line is fixed by \(y\), excluding \(P\). Again use all of \(V\) geometrically.

**Case \(w\ge4\).** Let \(m\) be the maximum Jordan length on \(W\). Even lengths have even multiplicity for orthogonal unipotents in odd characteristic, so \(m\le w-1\). If \(m\le w-2\), every product has eigenvalue 1 of multiplicity at least two. Indeed its characteristic polynomial is that of \(-x\) times a scalar rational function involving one entry pairing of \((z+x)^{-1}\), by the rank-one determinant formula. The pole order at 1 is at most \(m\). All \(v\) of the target norm class work.

If \(m=w-1\), split \(W=W_m\perp W_1\) rationally into the nondegenerate long block and a line, using the usual orthogonal unipotent decomposition in odd characteristic ([Gonshaw, Liebeck and O'Brien, §2.5](https://www.math.auckland.ac.nz/~obrien/research/unipotent.pdf)). Directly, for \(T=-x|_W-I\), the operator \(T^{m-1}\) is nonzero and self-adjoint since \(m\) is odd. Choose \(z\) with \((z,T^{m-1}z)\ne0\). The cyclic space generated by \(z\) is nondegenerate by its anti-triangular Gram matrix. Restrict \(v\) to \(W_m^\perp\). Its dimension is at least two, giving a positive proportion of the required norm class. Now \(y\) has eigenvalue 1 of multiplicity at least \(m\). The geometric parameter space in this subcase is \(W_m^\perp\).

## 3. The available directions

The short-root operation with a negative reflection varies any coordinate \(t_i\ne1\) of the semisimple parameter of \(x\), after translating all \(t_j\) by \(-1\). This is §2.4 of the main argument, since the negative reflection has all torus coordinates \(-1\). For the restricted parameter space \(W_m^\perp\) above, we only need to vary one \(-1\) coordinate. Degenerate the unipotent parts on the orthogonal blocks separately, preserving the restriction on \(v\). Mix the line \(W_1\) and a nonisotropic line of \(U\) by choosing \(v\) in their plane over the algebraic closure. The product there has determinant 1 and nonconstant trace, giving the desired reciprocal pair. The other eigenvalues stay fixed. This is the same line in the translated torus.

* When \(w>0\) the direction at \(-1\) is transverse to a fixed coordinate \(t_i=-1\). Use (5).
* When \(w=0,\ u=1\), all \(r\) coordinates are available. Use (4).
* When \(w=0,\ u\ge3\) and the unipotent on \(U\) has a block of length at least three, its geometric closure in \(\mathrm{SO}(U)\) contains a short root element by [GMT, Lemma 5.9](https://arxiv.org/pdf/1202.2627), with the rank-one case immediate in dimension three. Keep the other blocks semisimple and use the rank-one calculation with this root element and the negative reflection. This varies one of the fixed coordinates \(t_i=1\), giving (5).
* Otherwise, outside (R) there is a repeated eigenvalue in \(D\). Two coordinates satisfy \(t_i=t_j^{\pm1}\ne1\). The direction at \(i\) is transverse to this character relation. Again use (5).

There are boundedly many index and sign choices in this list. Use the largest subfamily of any nonempty independent set of nonreserved sources. By (4)–(5) its available neighbors outside \(P\) outnumber the whole set for large \(q\), since its size is \(o(q^r)\). The reservation lemma then proves the assertion. We never delete (R) on the output side. That stronger deletion could remove useful neighbors.
