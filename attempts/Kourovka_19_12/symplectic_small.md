# Completing symplectic transvection targets over the two smallest fields

We continue [the arbitrary-rank proof](transvection.md), using the same ordinary product arrows \(X\to [xT_v(k)]\). Here \(q=2\) and \(r\ge3\), or \(q=3\) and \(r\ge2\). This gives every remaining simple projective symplectic group for these multipliers. The finite check for \(\mathrm{Sp}_6(2)\) in [matrix_classes.cpp](matrix_classes.cpp) may be used throughout, so in the binary proof we assume \(r\ge4\).

This time first use the generalized \(\pm1\)-spaces **whenever they are nonzero**. The part \(D\) away from these eigenvalues is frozen in §§1–2.

## 1. A nonzero signed space over \(\mathbb F_3\)

The shear for any chain of length at least three from §3 of the earlier proof still gives a loop. On either signed space, after removing the scalar sign, assume \(N^2=0\) as there. Use the invertible symmetric matrix describing \(N\) and measure its entries in units of \(k\). A transvection can add \(vv^\mathsf{T}\) to this matrix. We use the usual classification of invertible symmetric forms over a finite field of odd order by dimension and determinant modulo squares.

For rank at least three the inverse form represents zero nontrivially. Use that vector in the update. The determinant is unchanged by the determinant lemma, hence this is a loop. The rank-zero and rank-one labels form a directed cycle
\[
                      0\longrightarrow [1]\longrightarrow [2]\longrightarrow0.
\]
In rank two interchange the anisotropic type \(A=[1,1]\) and hyperbolic type \(H=[1,2]\), where brackets denote diagonal matrices. Change a 1 to a 2, using \([2,2]\cong [1,1]\) on the return. The type \(H\) also has a loop by an isotropic vector for the inverse form. Thus each nonempty signed space has a partition into a three-cycle, a two-cycle when feasible, and looped singletons.

For fixed \(D\) and fixed ordered signed dimensions, a product matching uses a cycle on one nonempty space. Projective sign exchanges the two signed labels and negates \(D\). When the frozen data are not stabilized by sign, take only one representative for those data. Otherwise we have two equal nonempty signed dimensions and unordered pairs of labels. For labels in different cycles, choose a fixed ordering of the cycles and move the label in the first cycle. Within the three-cycle indexed \(0,1,2\), use
\[
            00\to01\to11\to12\to22\to02\to00.
\]
Within the two-cycle interchange \(AA,AH\) and use the loop on \(HH\). Repeated singleton labels have loops as well. Normalizing a negative space by its scalar sign commutes with the right multiplication used here.

## 2. A nonzero 1-space over \(\mathbb F_2\)

By a 1-space here we mean the entire generalized 1-primary component. We match its unipotent classes internally, using the canonical sums of [Gonshaw, Liebeck and O'Brien, Theorem 3.1](https://www.math.auckland.ac.nz/~obrien/research/unipotent.pdf), abbreviated GLO. Use the quadratic-refinement calculation of [§4 of the earlier proof](transvection.md), with parameter \(a=1\). On an individual summand with chains all of length \(m\ge3\), \(w\ne0\) fixed, \((u^{-1}-1)v=w\), the new operator has the same Jordan form. For the two possible types on a single even block or a pair of odd blocks, its type toggles exactly when \(Q_0(v)=1\). An even paired \(W(m)\), \(m\ge4\), always has a loop by the leading-power argument there.

Write \(N=u-I\) on this summand. For \(m\ge5\) take \(v=N^{m-2}z\) for a top vector \(z\), so \(w=N^{m-1}z\). Then
\[
     Q_0(v)=(N^{m-2}z,N^{m-3}z)=0.
\]
The first equality uses \(Q_0(Ny)=(Ny,y)\), and the second follows from \(N^*=u^{-1}-I\) and \(2m-5\ge m\). Thus all such vertices have loops.

Suppose now the maximum length is at most four.

* With a \(W(4)\) use its loop. Otherwise if a single four-block is present, a transvection on it toggles \(V(4)\) and \(V_1(4)\). In fact the preceding expression for \(Q_0(v)\) is now \((N^2z,Nz)=(N^3z,z)=1\) by nondegeneracy of the chain. If there is a \(V(2)\), the full class is unchanged because GLO conditions (iv)–(vi) give a unique rational representative for these geometric data. Without \(V(2)\), pair the two choices, replacing one \(V(4)\) by \(V_1(4)\) in the canonical form without a subscript. This also works for two single four-blocks. A three-pair cannot carry the extra subscript in the presence of a single four-block.
* With maximum length three, there is a paired three-block. The quadratic form on \(\ker N^\perp/\ker N\) on this summand is nondegenerate of dimension two, since \(Q_0\) vanishes on the fixed space. Choose a representative \(v\) of value 1 there, so \(w=(u^{-1}-1)v\ne0\) is fixed. This toggles \(W(3)\) and \(W_1(3)\). In the presence of \(V(2)\) the total class is unchanged by GLO (v)–(vi). Otherwise pair the two canonical choices, putting the subscript on one three-pair in the unsubscripted sum.
* With maximum length at most two use the symmetric matrices of §4 of the earlier proof. Pair the identity and rank one, and interchange the alternating and nonalternating types in each positive even rank. For odd rank \(l\ge3\) use \(I_l\) and add \(vv^\mathsf{T}\) for \(v=(1,1,0,\ldots,0)\). The determinant is unchanged, and the third diagonal entry ensures that the matrix stays nonalternating. This gives a loop.

All toggles are reversible since transvections have order two. No step needs letters or space from \(D\).

## 3. The part without eigenvalues \(1,-1\)

It remains to treat matrices supported entirely on \(D\). In this section the ordinary relation is symmetric even for \(q=3\). A similitude of nonsquare multiplier exchanges the two transvection classes but fixes every conjugacy class on \(D\) by the elementary-divisor classification proved in [§1 of the earlier proof](transvection.md). In particular any arrow from a transvection can be reversed with the prescribed class. Equivalently, conjugate the inverse-arrow construction by the similitude. The classification on \(D\) is valid for every \(q\), since its proof uses only norm surjectivity, separability and the unit span of the local ring.

For \(q=3\) use the whole space. For \(q=2\), freeze first the primary data for \(P(z)=z+1\), where \(z=x+x^{-1}\), and let \(2s\) be the dimension of the rest. Use the following construction for \(q=3\) with \(s=r\), and for \(q=2\) whenever \(s\ge3\). Here the permitted polynomials \(P\) on the active part have degree at least two in the binary case.

### Local arrows

If \(X^d P(X+X^{-1})\) is a pair of distinct reciprocal irreducibles, use a vector in one of its two dual, totally isotropic primary spaces for the transvection. This changes only an off-diagonal block between matrices with disjoint spectra and leaves the conjugacy class unchanged.

Otherwise the factor is irreducible of degree \(2d\). Put \(E=\mathbb F_{q^{2d}}, E_0=\mathbb F_{q^d}\). For clarity the following argument works for all \(d\) except that an internal arrow at exponent two will need \(q^d>2\). The semisimple part acts by a scalar \(\theta\) of degree \(2d\), with \(\theta^*=\theta^{-1}\) for \(a^*=a^{q^d}\). The form is the trace to \(\mathbb F_q\) of a skew-Hermitian form \(H\) over \(E/E_0\), preserved by the unipotent part. Define \(H\) by \((az,w)=\operatorname{Tr}_{E/\mathbb F_q}(aH(z,w))\), as in [the unitary proof](unitary_transvection.md). The same anti-triangular Gram argument there gives orthogonal single chains over \(E\), since multiplying by a nonzero skew scalar converts a skew-Hermitian form to a Hermitian one.

On any chain of length \(e\ge2\), choose \(v=\gamma w\) with \(w\) the bottom of the chain and \(z_0\) a top vector, \(w=(u-1)^{e-1}z_0\) for the unipotent \(u\). Right multiplication adds just the top-right block
\[
               a\longmapsto\theta k\gamma\,
                   \operatorname{Tr}_{E/\mathbb F_q}(a\gamma^*H(z_0,w)).
\]
A shear removes the non-\(E\)-linear Frobenius terms as in [the linear proof, §2](linear_transvection.md). Indeed on a term \(a\mapsto b a^{q^i}\) the commutator with multiplication by \(\theta\) multiplies the coefficient by \(\theta-\theta^{q^i}\ne0\) for \(0<i<2d\). The remaining addition is multiplication by \(\theta k\gamma\gamma^*H(z_0,w)\). For \(e\ge3\) the first superdiagonal remains \(\theta\), so the Jordan length stays \(e\). For \(e=2\) choose \(\gamma\) such that \(1+k\gamma\gamma^*H(z_0,w)\ne0\), possible if \(q^d>2\). This proves a loop by uniqueness of the symplectic class with these elementary divisors.

A repeated semisimple irreducible of this kind can instead be turned into one chain of length two over \(E\), leaving the other copies unchanged. Choose a hyperbolic \(E\)-pair in its multiplicity space, use the transvection in the first isotropic line, and repeat the displayed calculation with the second line in place of the top of the chain. The original off-diagonal entry is zero, so the resulting \(E\)-linear entry is nonzero. The characteristic polynomial is preserved. This last construction works also when \(q^d=2\).

### Matching the active part

Pair each semisimple vertex with a repeated factor and no distinct reciprocal pair to such a nonsemisimple vertex. Different inputs give different outputs since their characteristic polynomials distinguish the semisimple classes, also up to projective sign. Every other nonregular vertex has a loop by the local arrows.

The regular semisimple vertices form a complete graph on distinct labels. In fact given two different polynomials of the same total degree on the active part, cancel common factors and use the replacement calculation of [transvection.md, §1](transvection.md) on the remaining coprime squarefree reciprocal polynomials. To make this extension explicit, replace \(B\) there by the product of the residue fields for the irreducibles in the remaining input polynomial in \(z\), and \(A\) by its quadratic étale algebra. One generator on each simple block gives a cyclic vector on the sum by coprimality. The norm on units is onto componentwise. The linear map \(L\) there is injective, and its image belongs to the reciprocal subspace even in the binary case. Indeed all residue fields in \(B\) have more than two elements, so units span the product by changing a single coordinate of a unit and taking differences. A nonunit \(h\) vanishes on some factor and leaves that factor in the resulting characteristic polynomial, impossible by coprimality. This proves the claimed arrow. Reattach the frozen summands.

There are at least two regular labels. In the binary case there are at least two irreducibles of degree \(s\ge3\). In the ternary case there are at least three of degree \(s\ge2\), giving at least two orbits modulo sign. These counts follow by subtracting \(\sum_{j=1}^{\lfloor s/2\rfloor} q^j\) from \(q^s\) and dividing by \(s\) (or use the exact count at \(s=2,3\)). Every such polynomial is realized by a symplectic isometry. For a reciprocal pair use a companion and its inverse transpose on dual summands. For an irreducible reciprocal factor use multiplication by a root on \(E\) with form \(\operatorname{Tr}_{E/\mathbb F_q}(c a b^*)\) for \(0\ne c\) with \(c^*=-c\). This form is alternating also in characteristic two by the trace in stages. Now use a cyclic shift on all regular labels.

## 4. Binary residual degree \(s<3\)

The nonfrozen space is either empty or corresponds to the unique quadratic \(P(z)=z^2+z+1\) of exponent one. Its data are fixed. The degree-one label \(z+1\) occupies half-dimension \(h=r-s\ge2\) since \(r\ge4\). It is the irreducible reciprocal factor \(X^2+X+1\). If it has a chain of length at least three use the loop above. Otherwise its data are the number \(a\) of length-two chains and \(h-2a\) length-one chains.

Interchange \(a=0\) and \(a=1\) by the repeated semisimple construction. For \(a\ge2\), use a vector which is the sum of bottom vectors on two length-two chains. In the same block calculation the \(E\)-linear change to the first superdiagonal, after factoring out \(\theta\), replaces \(I_2\) by \(I_2+\mathbf1\mathbf1^\mathsf{T}\), with \(\mathbf1=(1,1)^\mathsf{T}\). Indeed \(H(z_i,w_i)\) is fixed by \(*\) for each length-two chain by skew-Hermitian symmetry and \(u\)-invariance, hence is the unique nonzero element of \(E_0=\mathbb F_2\). The non-\(E\)-linear terms are removed entry by entry as before. This matrix is invertible, preserving both chains and giving a loop. This exhausts the binary case.

Together with the exact small-group check, the proof covers all simple projective symplectic groups over both fields for these targets.
