# Combining primary characters by two rational Levis

We prove the character input of [the type A argument, §1.2](type_A.md). In this appendix \(m_i\) denotes the partition size called \(m_i^\prime\) there. Formula (2) refers to that argument.

Use \(Q=\epsilon q\). Write \(D_j=\mathrm{GL}_j^\epsilon(q)\), and write \(T_a\) for the cyclic group of order \(|Q^a-1|\). In particular the sign in the group over an extension of degree \(a\) is \(\epsilon^a\).

There are **two** rational Levis involved. A primary character indexed by an orbit of size \(d\) and a partition of \(m\) is a character of \(D_{dm}\). It is permissible to put such characters on the factors of
\[
    L_0^F=\prod_i D_{d_i m_i}.
\]
The other Levi, inside this one, has finite group
\[
    L_1^F=\prod_i \mathrm{GL}_{m_i}^{\epsilon^{d_i}}(q^{d_i}).
\]
The character on its \(i\)-th factor is a determinant twist of a **unipotent** character of degree parameter \(m_i\). For instance \(d_1=2,m_1=1,d_2=m_2=1\) would put a primary character of \(D_2\) on a cyclic factor \(T_2\) if one used the Levi following (1.7) literally. In the notation of [Lewis–Vinroot §§1.8–1.10](https://arxiv.org/pdf/2509.02725), the multiset for the product of primary characters must be \(\{(1,d_i m_i)\}\). The multiset printed there, \(\{(d_i,m_i)\}\), belongs to the description using twisted unipotent characters. No restriction of the primary characters to the smaller groups is intended.

Here is a proof which does not require (1.7). Use the primary formula (1.6), the degree formula in Proposition 1.9, and the ordinary torus inner product formula of Deligne–Lusztig, stated in [Taylor, Theorem 5.45](https://pages.uoregon.edu/belias/WARTHOG/DLtheory/TaylorReductiveGroups.pdf#page=53). Use compatible parabolics for transitivity of Lusztig induction, as in the proof of [Michel, Proposition 14.3](https://webusers.imj-prg.fr/~jean.michel/papiers/lectures_beijing_2015.pdf#page=62). Explicitly, if \(M\subset L\subset D\), take a parabolic \(P=L U\) and, in \(L\), a parabolic \(M V\). The parabolic for the composite has radical \(V U\) and lies inside \(P\). The Levis are \(F\)-stable. The parabolics need not be \(F\)-stable. This specifies the inclusion direction even where the introductory sentence of Proposition 14.3 reverses the parabolic names. In type A one can realize the Levis by decomposing the geometric space into blocks, permuting each orbit of \(d_i\) equal blocks cyclically under the signed Frobenius. Lang's theorem supplies a rational realization.

For distinct parameter orbits \(\theta_i\) of lengths \(d_i\), define the virtual character
\[
 \Psi=R_{L_0}^{D}\left(\boxtimes_i\chi^{\theta_i,\lambda_i}\right),\qquad
 |\lambda_i|=m_i,\quad\sum_i d_i m_i=n.
\]
Here and below the superscript \(F\) on the arguments of \(R\) is suppressed. Lusztig induction sends virtual characters to virtual characters by its alternating cohomology definition. On expanding (1.6) and using transitivity, the terms correspond to partitions \(\gamma_i\vdash m_i\). Up to a sign independent of the \(\gamma_i\), the coefficient is \(\prod_i \omega^{\lambda_i}(\gamma_i)/z_{\gamma_i}\). A part \(j\) of \(\gamma_i\) becomes a cycle of length \(d_i j\) decorated by the character pulled back along
\[
 T_{d_i j}\longrightarrow T_{d_i},\qquad
 z\longmapsto z^{1+Q^{d_i}+\cdots+Q^{(j-1)d_i}} .
\]
This map is surjective by cyclicity. It is also the determinant on this factor of the extension torus, by multiplying its signed Frobenius orbit of eigenvalues. Pullback therefore preserves the orbit length. This calculation uses \(Q^{d_i}\), including when it is negative.

For clarity, the rational normalizer of an algebraic torus modulo its rational points acts by independent rotations and permutations of cycles of the same length. In diagonal coordinates Frobenius acts by the cycle permutation followed by the uniform \(Q\)-power map. Its action on the permutation Weyl group is thus conjugation by the permutation. Every commuting permutation lifts rationally by Lang for the torus. Rotation acts on a cyclic factor by \(Q\) or its inverse, depending on the chosen direction. A rotation preserves a particular decoration precisely when its displacement is a multiple of \(d_i\). Cycles can be interchanged by a transporter only within the same parameter orbit and at the same length. Consequently distinct decorated data have scalar product zero. For equal data the scalar product is
\[
 \prod_{i,j} j^{b_{ij}}b_{ij}!=\prod_i z_{\gamma_i},
 \qquad b_{ij}=\#\{\text{parts }j\text{ in }\gamma_i\}.
\]
This is the rational transporter formula divided by the torus order. Taking scalar products of the expansions now gives norm one by symmetric-group character orthogonality, and orthogonality for all different multipartitions, including different supports. A virtual character of norm one is a signed irreducible character. These give all irreducibles. Indeed, on either the eigenvalue side or the character side, the number of parameters fixed by the \(a\)-th power of signed Frobenius is \(|Q^a-1|\). On the character side the direct limit along the injective pullbacks is a union of cyclic groups with a unique subgroup of every order prime to the characteristic. Each such order divides some \(|Q^a-1|\). Möbius inversion gives identical orbit counts. Conjugacy classes correspond to partitions assigned to eigenvalue orbits, with the same weighted size condition. This is the ordinary class parametrization in Lewis–Vinroot. Thus the orthogonal list already has the number of conjugacy classes.

Inside each factor of \(L_0\), expand the unipotent character of the corresponding factor of \(L_1\) by (1.6) with the trivial parameter, and twist by the determinant character with parameter \(\theta_i\). Tensoring by a character through the determinant commutes with induction when the source twist is its restriction. For torus induction this follows directly from the defining variety \(g^{-1}F(g)\in U\). Its determinant lies in the finite fixed determinant group. Multiplication by the determinant character of \(g\) on the resulting open-and-closed pieces matches the left and right twists, since \(U\) has determinant one. The same argument applies to a block Levi. The cycles and twists after transitivity are exactly those above. Thus the induction from \(L_1\) gives the same answer up to a global sign. No multiplication of nonintegral symmetric-group coefficients occurs in the valuation argument.

For completeness, inducing block sign characters corresponds to tensoring a Young permutation character by sign. The resulting integer matrix is unitriangular with rows ordered by dominance and columns transposed. The coefficient of the diagonal is one because the only semistandard filling of shape and weight \(\mu\) has row \(i\) filled by \(i\). Column strictness forces the first \(i\) letters to occur in the first \(i\) rows, proving the necessary dominance. This is Young's rule, or equivalently the iterated horizontal-strip Pieri rule. Overall signs only change rows or columns by units. Its inverse over the integers supplies the integral expansion into induced block Steinbergs. The primary degree valuations add since the degree ratio for induction at the identity is a \(p\)-unit by the Steinberg identity of [Digne–Michel, Proposition 5.1](https://msp.org/pjm/2015/279-1/pjm-v279-n1-p10-p.pdf). This proves the precise character input used for (3) and (4).

For the last prime-dimensional application, an irreducible target cannot meet a proper rational block Levi \(L_0\). The only partitions that can occur for a single parameter are hooks by the symmetric character at a full cycle. For \(d=n\), every member of the extension torus fixing a nonzero vector is the identity. Formula (2) therefore gives zero on the \(n\)-cycle, as required.
