# Symplectic transvection targets in arbitrary rank

**Claim.** Let \(G=\mathrm{PSp}_{2r}(q)\), \(r\ge1\), \(q\ge4\). For every target class \(C\) which is the image of a symplectic transvection, multiplication by \(C\) admits a permutation of the conjugacy classes supported on the product relation. In particular the original inequality holds for this multiplier in every rank. This proof does not need an unspecified large-field bound.

Work with the **ordinary** relation \(X\longrightarrow Y\) meaning \(Y\subseteq XC\). A permutation using these arrows proves the required inequality immediately. Write \(T_v(k)z=z+k(z,v)v\) on a symplectic vector space with alternating form \((\, ,\, )\). Keep a fixed \(k\ne0\), taking \(v\) arbitrary nonzero. This is one transvection class in \(\mathrm{Sp}\) by transitivity on vectors. Varying \(k\) up to nonzero squares gives all such classes. Classes of \(G\) are exactly the orbits of \(\mathrm{Sp}\)-classes under scalar sign.

Each isometry \(x\) splits canonically over the ground field as an orthogonal sum of its generalized \(+1,-1\) parts (only one part in characteristic two) and the remaining space \(D\). This follows from the pairing of generalized eigenspaces at reciprocal eigenvalues. Classes in the full symplectic group are determined by the classes on these summands, since isometries on summands combine. We first construct a matching for \(D\ne0\), acting there alone.

## 1. Replacing a cyclic block

On \(D\) write \(s=x+x^{-1}\). It is self-adjoint and has no eigenvalues \(2,-2\). Split orthogonally according to monic irreducibles \(P\) of \(s\). The following description and replacement rule apply over \(\mathbb F_q\) in either characteristic.

For \(d=\deg P\), a block of exponent \(e\) is cyclic for \(x\), of dimension \(2de\) and characteristic polynomial
\[
                    F_P(X)=X^{de}P(X+X^{-1})^e .
\]
There is one isometry class per block. The \(P\)-component is an orthogonal sum of these blocks with a unique multiset of exponents. Moreover for **any** other allowed \(P'\) of the same degree, one such block can be replaced by a block with \(P'\) and the same exponent, leaving every other block unchanged, by multiplication by \(T_v(k)\).

Here are details, including rational realization. Let \(e\) be maximal on a nonzero \(P\)-component, \(m=de\), and put
\[
       B=\mathbb F_q[z]/P(z)^e,\qquad
       A=B[t]/(t^2-zt+1),\qquad t^*=t^{-1}=z-t.
\]
The element \(t-t^{-1}\) is a unit. The two algebras act by \(s,x\) and \(*\) is adjoint. The norm \(a\mapsto aa^*\) maps \(A^\times\) onto \(B^\times\). Modulo \(P\) this is the split quadratic norm or the quadratic finite-field norm. At each subsequent layer multiply by \(1+P^j b\) to correct the norm by \(1+P^j(b+b^*)\) modulo \(P^{j+1}\). The residue trace is onto, including in characteristic two.

Choose \(v_0\) with \((P(s)^{e-1}x v_0,v_0)\ne0\). Otherwise polarization would make \(P(s)^{e-1}x\) self-adjoint, contradicting invertibility of \(x-x^{-1}\) and maximality of \(e\). Pull back the form by \(a\mapsto a v_0\) on \(A\). It has the form \(\ell(ab^*)\), where \(\ell(c)=(c v_0,v_0)\). Its radical is a \(*\)-stable ideal, since \(\ell(c^*)=-\ell(c)\). Any nonzero such ideal contains \(P^{e-1}A\). Indeed \(A\simeq\mathbb F_q[X]/F_P(X)\) by \(X\mapsto t\), and \(X^dP(X+X^{-1})\) has distinct roots forming either one Frobenius orbit or two exchanged by inversion. This follows by taking the two reciprocal roots above each root of \(P\). The elementary ideals in the resulting one or two local factors are just powers of their maximal ideals. The choice of \(v_0\) rules out a nonzero radical. We have a nondegenerate cyclic summand. Repeat on the orthogonal complement. The multiset of exponents is recovered, for example, from the nullities of \(P(s)^j\).

For uniqueness, \(\ell\) vanishes on \(B\) because \((v_0,v_0)=0\) and the powers of \(z=t+t^{-1}\) are linear combinations of \(1\) and \(t^j+t^{-j}\). Thus \(\ell\) belongs to the \(m\)-dimensional space of functionals killing \(B\). The linear map \(h\in B\mapsto \ell(h\,\cdot\,)\) is injective by nondegeneracy, hence onto that space. Any other nondegenerate alternating block form corresponds to a unit \(h\), since a nonunit has nonzero annihilator. Surjectivity of the norm gives the required change of cyclic generator.

Finally set \(v=a v_0\) for a unit \(a\in A\). By the rank-one determinant formula the characteristic polynomial after right multiplication by the transvection is
\[
        F_P(X)-k F_P(X)\big((XI-x)^{-1}x\,h v_0,v_0\big),
                \qquad h=aa^* .
\]
Call the subtracted polynomial \(L(h)\). It depends linearly and injectively on \(h\in B\). If it vanishes, expansion at infinity makes \(h v_0\) orthogonal to all \(x^{-j}v_0,\ j\ge1\), a spanning set. Its image is the space of reciprocal polynomials relative to degree \(2m\) with zero constant and leading coefficients. Indeed this space has dimension \(m\), the assertion holds on units by symplecticity, and units span \(B\) (all nonunits are differences of units). Consequently \(L(h)=F_P-F_{P'}\) has a solution. It is a unit. Otherwise \(h\in P B\) and the denominator of the displayed resolvent pairing divides \((X^d P(X+X^{-1}))^{e-1}\), since this polynomial annihilates \(h v_0\). Thus \(L(h)\) would be divisible by \(X^d P(X+X^{-1})\), contradicting coprimality. Realize this \(h\) as a norm. The new isometry is cyclic because \(v\) is cyclic for \(x\) and the successive powers of \(xT_v(k)\) on \(v\) differ from those of \(x\) only by earlier terms. Uniqueness of the block proves the replacement rule in both directions for the **same** \(k\).

## 2. The finite matching on labels

Choose the lexicographically first pair \((d,e)\) occurring on \(D\), a choice unchanged by the replacement. Fix the remaining block data including the \(\pm1\) spaces, and fix the total \(h>0\) of the selected blocks. Their multiplicities are
\[
                  (n_1,\ldots,n_b)\in\mathbb N^b,\qquad \sum n_i=h,
\]
where \(b\) counts the allowed degree-\(d\) irreducibles. Every transfer of one unit between distinct coordinates is an allowable arrow. Sign acts by \(P(z)\mapsto(-1)^d P(-z)\). Choose the outside data up to sign and a representative. If its stabilizer is trivial, work with all vectors. Otherwise work with the quotient by the coordinate involution, allowing loops from identifications. These sets partition the projective classes under consideration.

For \(d=1\), \(b=q-2\) in odd characteristic and \(b=q-1\) in even characteristic. For \(d\ge2\), \(b\ge5\). In degree two there are \(q(q-1)/2\), and for \(d\ge3\) at least \((q^d-\sum_{j=1}^{\lfloor d/2\rfloor}q^j)/d\) by excluding all proper subfields.

For the ordinary transfer graph with \(b\ge3\), let \(I\) be independent and \(s(n)\) the number of nonzero coordinates. The vectors one removal below distinct members of \(I\) are disjoint sets. Each such lower vector gives a clique of \(b\) vertices by adding one unit. Give a neighbor \(y\) a charge of \(1/s(y)\) per such clique containing it. It receives at most 1 in total, since each clique through it is specified by a removal. Each \(n\in I\) contributes at least
\[
                       \frac{s(n)(b-1)}{s(n)+1}\ge1
\]
to these charges, because a neighbor has support at most \(s(n)+1\). Thus the independent-set criterion applies.

When \(b\ge5\) the same expression is at least 2. Lift an independent set from the involution quotient. The lift is independent because loops upstairs or edges within an orbit give loops downstairs. Its neighborhood upstairs has at least twice the size of the lift, and projection loses at most a factor of two. This proves the quotient assertion.

The only smaller nontrivial quotient needed is \(q=5,d=1,b=3\), with two labels exchanged. Choose representatives \((a,b',c)\) with \(a\ge b'\), and row \(s=a+b'\). Each row is a path indexed by \(b'=0,\ldots,\lfloor s/2\rfloor\), with a loop at its last vertex when \(s\) is odd. Pair the singleton rows 0 and 1. For every positive multiple of four \(s\le h\), pair the first (\(b'=0\)) vertices in rows \(s\) and \(s-1\). Pair consecutive vertices of the remaining path in row \(s\), and use the last loop after consecutive pairs in row \(s-1\). Every other even row has even size. The remaining odd rows admit consecutive pairs and a final loop when needed. The cross-row pairs are transfers to or from coordinate \(c\). This completes the case \(D\ne0\).

## 3. Only eigenvalues \(1,-1\), odd characteristic

Now \(D=0\). Whenever a Jordan block has length at least three, work on that generalized eigenspace after removing its scalar sign, writing the unipotent as \(x_0\). Choose \(v,w\) with \(x_0v=v+w\), \(x_0w=w\ne0\) and \(v\in\operatorname{im}(x_0-1)\), using the bottom of the chain. Then \((v,w)=0\). The shear
\[
          A_a(z)=z+a\big((z,w)v+(z,v)w\big)
\]
is symplectic since the plane is totally isotropic and the two cross terms cancel. Conjugating it by \(x_0\) replaces \(v\) by \(v+w\), so \(x_0 A_a x_0^{-1}=A_a T_w(2a)\). Thus \(A_a^{-1}x_0 A_a=x_0 T_w(2a)\) and every prescribed nonzero parameter gives a loop in the ordinary graph.

For blocks of length at most two write \(x_0=1+N\) separately after removing either sign. Its image \(L=\operatorname{im}N\) is totally isotropic and \(N^*=-N\). In hyperbolic coordinates for \(L\) and a dual space the only nonzero block of \(N\) is an invertible symmetric matrix, classified up to congruence. This follows from \(\ker N=L^\perp\) and arbitrary change of basis on \(L\) with contragredient change on its dual. Use the convention in which a diagonal entry \(a\) denotes \(T_w(a)\) on a hyperbolic plane. Such entries may be rescaled by squares. Multiplication on a line changes \(a\) by \(k\) times any nonzero square.

If the rank is at least two, diagonalize so the first entry is in either desired square class, since a nondegenerate binary form represents all nonzero values. Choose \(b\ne0,\pm1\) and use \(a=k/(b^2-1)\) for that entry. Adding \(k\) gives \(b^2a\), a loop. Thus all these vertices can be fixed.

For rank one let \(S\) denote the square class of \(k\) and \(T\) the other class. For rank zero write \(0\). On a positive-dimensional signed space there are just these three labels. For \(q\ge7\) both rank-one labels have loops. Indeed for a nonzero \(a\) the number of nonzero square \(t\) with \(1+(k/a)t\) a nonzero square is at least \((q-5)/4>0\). This follows by expanding the two quadratic-character indicators away from the two zeros and using \(\sum_z\chi(z(z+1))=-1\). If \(-1\) is a square, interchange \(0,S\) and fix \(T\). If \(-1\) is a nonsquare, use \(0\to S\to T\to0\). The middle arrow follows by the same character count with the opposite prescribed sign. When there are two signed spaces, fix every vertex except the one with both ranks zero and the one or two partners just described on a single chosen space. If dimensions coincide choose either space for these partners. They still have distinct projective labels, and all unused vertices have a rank-one loop.

For \(q=5\) there are arrows in both directions between \(0,S\) and between \(S,T\), and \(T\) has a loop, as one sees by using entries in units of \(k\) modulo 5. For one signed space interchange \(0,S\) and fix \(T\). For two of different dimensions, apply this permutation on the larger one for each label on the smaller. In equal dimensions take unordered pairs, interchange \(00,0S\) and \(SS,ST\), and fix \(0T,TT\). All choices respect the projective identification.

## 4. Only eigenvalue 1, characteristic two

Here all transvections are conjugate. We use [Gonshaw, Liebeck and O'Brien, Theorem 3.1 and Lemma 3.3](https://www.math.auckland.ac.nz/~obrien/research/unipotent.pdf) for the following facts. Unipotents in symplectic groups are orthogonal sums of single even blocks \(V_\beta(m)\) and paired equal blocks \(W_\beta(m)\) in the notation of that paper, where the paired blocks include \(W(m)\) for even \(m\). For a single block of length \(m\ge4\) or a pair of odd length \(m\ge3\), the two possible rational types on this summand are distinguished by the type of an invariant quadratic refinement of the symplectic form. For the paired even type \(W(m)\) the two chains lie in dual invariant totally isotropic spaces. For any of these summands with \(m\ge3\) there is an invariant quadratic refinement \(Q_0\) vanishing on the fixed space. This last property is also immediate for the paired even type by using the natural hyperbolic refinement on the dual spaces.

Here is the loop construction on a summand of length \(m\ge3\), writing its operator as \(u\). Choose \(0\ne w\in\ker(u-1)\) and \(v\) with \((u^{-1}-1)v=w\), \(v\in\operatorname{im}(u-1)\). Such preimages exist since all chains have length \(m\ge3\). In particular \((v,w)=0\). Put \(y_a=u T_w(a)\). For each \(a\),
\[
         (y_a-1)^j=(u-1)^j\quad(j\ge2),\qquad
         Q_a(z)=Q_0(z)+a(z,v)^2\quad\text{is invariant under }y_a.
\]
For the first identity the two mixed products and the square of the added rank-one map vanish. For the second, \(Q_0(T_w(a)z)=Q_0(z)+a(z,w)^2\) since \(Q_0(w)=0\), and \((y_a z,v)=(z,v+w)\). The Jordan sizes stay the same, since the rank of the \((m-1)\)-st power already forces all the original blocks of length \(m\).

For a paired even summand of length \(m\ge4\), the condition
\[
                  ((u-1)^{m-1}z,z)=0\quad\text{for all }z
\]
persists. It holds on the two dual isotropic spaces and hence on their sum because the leading power is self-adjoint in characteristic two. It fails for a single length-\(m\) summand since its leading power has rank one and an alternating bilinear form has even rank. Thus the paired even type cannot become two single blocks, and is unique by the cited classification.

In the other two cases choose \(a\ne0\) with \(\operatorname{Tr}_{\mathbb F_q/\mathbb F_2}(aQ_0(v))=0\), possible for \(q\ge4\). The refinement \(Q_a\) then has the same type as \(Q_0\). Indeed take a symplectic basis starting with \(v\). Only the value on its partner changes, by \(a\), so the absolute trace of the Arf invariant is unchanged. The type is independent of the choice of invariant refinement for \(u\) or \(y_a\). Any other one differs by a square of a linear functional from a fixed vector, and the indicated refinements vanish on the fixed space (the two fixed spaces agree since they have equal dimension and \(\ker(u-1)\subseteq\ker(y_a-1)\)). The same Arf calculation applies. The classification therefore gives \(y_a\) conjugate to \(u\). Use the resulting loop on the whole orthogonal sum.

Finally, for \(N=u-I\) with \(N^2=0\) the same symmetric-matrix description as in §3 applies. Nondegenerate symmetric forms in characteristic two over this finite field have one nonalternating congruence type in each positive rank and one alternating type in each positive even rank. In fact one can split off nonisotropic lines, and a line plus a hyperbolic alternating plane is congruent to three equal diagonal entries after scaling (use the vector of all ones in dimension three). For even positive rank interchange the alternating and nonalternating types at that rank. Adding a nonzero rank-one symmetric term along any basis vector to an invertible alternating matrix keeps it invertible since its inverse is alternating, and makes it nonalternating. This is multiplication by a transvection. The reverse arrow uses the same involution. Interchange rank zero and rank one. All remaining positive odd ranks have a loop by changing one nonzero diagonal entry to a different nonzero value, possible over \(q\ge4\).

This finishes all cases of the claim. The field sizes 2 and 3 are not included in this argument. The proof uses a permutation for one multiplier at a time, exactly as in the original definition.
