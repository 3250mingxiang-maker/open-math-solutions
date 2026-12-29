# Linear and unitary groups

These are partial results for Problem 19.12. The proofs use the symmetric relation from [the main report](solution.md). Fix the target class \(C\). An edge \(X,Y\) means \(C\subseteq XY\). Equivalently, \(XYC^{-1}\) contains the identity. A pair of distinct vertices connected by an edge can be interchanged in a permutation certificate. An edge from a vertex to itself is a loop. In what follows the identity target is handled by inversion.

## 1. Dimension three, all simple cases

**Claim.** Both \(\mathrm{PSL}_3(q)\) for \(q\ge2\) and \(\mathrm{PSU}_3(q)\) for \(q\ge3\) are conjugacy-expansive.

### Input from class product theory

I use S. Yu. Orevkov, [Products of conjugacy classes in finite unitary groups](https://www.math.univ-toulouse.fr/~orevkov/u3q.pdf), in particular Table 1, §§1.5–1.7, Theorems 1.3 and 1.6, and the list of exceptions in Table 2. The [journal record](https://www.numdam.org/articles/10.5802/afst.1371/) gives the published version. I follow the numbering of the linked author PDF. That paper treats both the linear and the unitary cases. The application to a matching below is a separate argument.

Suppose \(q\ge5\). Write \(\epsilon=1\) in the linear case and \(-1\) in the unitary case. Put \(v=q-\epsilon\), \(z=\gcd(3,v)\), \(h=v/z\). The cyclic group \(\Omega\) of order \(v\) is the base-field multiplicative group in the linear case and the norm-one subgroup of \(\mathbb F_{q^2}^*\) in the unitary case. The scalar center of the special group is \(Z=\Omega[3]\). Work with determinant-one lifts and use the following types. Passing to inverse preserves each type.

| Type | Jordan or eigenvalue description | Number of projective classes |
|---|---|---:|
| 1 | Scalar | 1 |
| 2 | Scalar times a transvection | 1 |
| 3 | Scalar times a unipotent with one block of length 3 | \(z\) |
| 4 | Semisimple, eigenvalues \(a,a,a^{-2}\), \(a^3\ne1\) | \(h-1\) |
| 5 | As in 4 with a block of length 2 at \(a\) | \(h-1\) |
| 6 | Three distinct eigenvalues in \(\Omega\) | \(N_6\) |
| 7 | One eigenvalue in \(\Omega\) and a two-element orbit outside | \(N_7=(q^2-1-v)/(2z)\) |
| 8 | A three-element orbit | \(N_8=(q^2+\epsilon q+1-z)/(3z)\) |

The orbit map on eigenvalues is \(u\mapsto u^{\epsilon q}\). In the special group only type 3 can split from the ambient linear or unitary group. Scalar multiplication shifts the scalar label of type 3 and keeps its splitting label. This explains its count. In type 7 one chooses a nonzero element of \(\mathbb F_{q^2}\) outside \(\Omega\) up to the orbit map. The remaining eigenvalue is forced by the determinant. Scaling acts freely on this data because of the unique eigenvalue in \(\Omega\). In type 8 the determinant-one condition picks out the subgroup of order \(q^2+\epsilon q+1\), with \(z\) elements of orbit size one. A nonidentity central scalar stabilizing a triple would make the triple \(\{u,u\zeta,u\zeta^2\}\) for a primitive cube root \(\zeta\). Its determinant would give \(u^3=1\), impossible in type 8. This proves the counts.

We have \(N_7,N_8\ge h\ge2\). Indeed \(N_7/h=(q+\epsilon-1)/2\) and \(q^2+\epsilon q+1-z\ge3(q-\epsilon)\) for \(q\ge5\). In the unitary case \(N_6\ge2\). If \(b\) generates \(\Omega\) of order \(v\ge6\), the triples \(\{1,b,b^{-1}\}\) and \(\{1,b^2,b^{-2}\}\) represent different classes even up to scalar multiplication. The first has a pair with ratio \(b\) and the second does not.

### The matching

First interchange the identity and \(C\). Call types 2 and 4 the set \(L\), of size \(h\). I give the remaining assignments explicitly. In each use of Orevkov the determinant condition holds for the chosen lifts. For triples of noncentral elements the rank condition is automatic unless at least two types belong to \(L\). When exactly two do, their eigenvalues of geometric multiplicity two must multiply with some eigenvalue of the third element to give 1, as in formula (3′) of the author PDF.

**Case \(C\notin L\), \(C\ne1\).** When \(C\) has type 8, interchange the \(h\) vertices of \(L\) with distinct vertices of type 7. Otherwise interchange them with distinct vertices of type 8. None of the triples used has an exception in Theorems 1.3 or 1.6. In particular there is no triple of type \((8,8,2)\). Every remaining vertex can take a loop, since every type in its triple belongs to \(\{3,5,6,7,8\}\) and \(q\ge5\).

**Case \(C\in L\).** The projective classes in \(L\) correspond bijectively to the repeated eigenvalue \(a\) modulo \(Z\), with the trivial coset corresponding to type 2. For each \(X\in L\setminus\{C\}\), choose a partner \(Y\) of type 7 with unique eigenvalue in \(\Omega\) equal to \(\gamma=a_C/a_X\). Such a class exists. The map \(u\mapsto u^{1+\epsilon q}\) from \(\mathbb F_{q^2}^*\) onto \(\Omega\) has fibers of size \(q+\epsilon\). At most two elements of any fiber are in \(\Omega\), since on \(\Omega\) the map is squaring. Take \(u\notin\Omega\) in the fiber over \(\gamma^{-1}\). Different \(X\)'s require different cosets of \(\gamma\), so the partners are distinct. The rank condition holds for \(X,Y,C^{-1}\) and neither list of exceptions prohibits such a triple. Interchange each pair.

For the remaining vertices proceed as follows.

* Every unused type 7 vertex can take a loop. Every type 3 vertex can take a loop as well. The two occurrences of type 3 have the same splitting label, avoiding the extra special-group exceptions.
* For \(C\) of type 4, interchange all type 5 vertices with distinct type 8 vertices. The triple \((5,8,4)\) is allowed. Give loops to the remaining type 8 and type 6 vertices.
* For \(C\) of type 2, give loops to type 5 vertices. In the unitary case the possible obstruction for \((5,5,2)\) is Orevkov's \(\delta_{211}=1\). With the two equal type 5 lifts and a transvection lift of \(C^{-1}\), the corresponding product of eigenvalues is \(a^{-2}a=a^{-1}\ne1\). Within type 8 use a permutation avoiding \(X\mapsto X^{-1}\). Within type 6 do the same in the unitary case, and use loops in the linear case. Such permutations exist on each indicated set of size at least two by composing inversion with a fixed-point-free permutation. The exceptions for \((8,8,2)\), and for unitary \((6,6,2)\), would require reciprocal eigenvalue triples and thus inverse projective classes. In type 8 one reciprocal pair already determines the two orbits. In type 6 the exceptional condition matches all three eigenvalues.

This constructs the required permutation in every case for \(q\ge5\).

### Small fields

The accompanying `psl3.py` closes the small cases by exact enumeration. It represents a projective matrix by scaling its first nonzero entry to 1. Starting from determinant-one generators, equality of images under this normalization is exactly equality modulo the scalar center. For the unitary cases the Hermitian form has the anti-diagonal identity matrix \(J\). The generators are \(-J\) and upper unitriangular matrices with entries \(a,b,-a^q\) in positions \(12,13,23\) and \(b+b^q=-a^{q+1}\). The code checks their inverses against the form. The computed size equals \(q^3(q^3-\epsilon)(q^2-1)/z\) in each case. Conjugation orbits under the generators then give the full classes. For each fixed multiplier \(c\), the pairs \(([x],[xc])\) for all \(x\) give the ordinary, unsymmetrized support graph. Every matching is checked against actual products.

| Group | Order | Classes | Perfect matchings checked |
|---|---:|---:|---:|
| \(\mathrm{PSL}_3(2)\) | 168 | 6 | 6 |
| \(\mathrm{PSL}_3(3)\) | 5,616 | 12 | 12 |
| \(\mathrm{PSL}_3(4)\) | 20,160 | 10 | 10 |
| \(\mathrm{PSU}_3(3)\) | 6,048 | 14 | 14 |
| \(\mathrm{PSU}_3(4)\) | 62,400 | 22 | 22 |

## 2. Fixed dimension over sufficiently large fields

**Claim.** For every fixed \(n\ge3\) there is \(Q(n)\) such that both \(\mathrm{PSL}_n(q)\) and \(\mathrm{PSU}_n(q)\) are conjugacy-expansive for all prime powers \(q>Q(n)\). All estimates below are uniform in the target class and the characteristic, with constants depending on \(n\). No numerical value of \(Q(n)\) is claimed.

Write \(S=\mathrm{SL}_n(q)\) or \(\mathrm{SU}_n(q)\), \(G=S/Z(S)\). Fix a nonidentity target \(C\) and representatives \(c,x\) in \(S\) of \(C,X\). Its neighbors at \(X\) are the classes of
\[
              x^{-1}g c g^{-1},\qquad g\in S,
\]
viewed projectively. Write \(d(X)\) for the number of distinct geometric eigenvalues, well-defined up to scaling the spectrum. The argument pairs off vertices with \(d<n\) in increasing order. For the remaining vertices it uses an independent-set bound.

### 2.1 Counting vertices

The number of classes of level \(d\) is \(O_n(q^{d-1})\). For \(d\ge2\) the number having a specified eigenvalue in some lift is \(O_n(q^{d-2})\), uniformly in that eigenvalue.

Here are details. A geometric Jordan form accounts for at most one class of the full general linear or unitary group. For the latter assertion one can apply Lang–Steinberg to the geometric centralizer in \(\mathrm{GL}_n\), which is connected since it is the invertible locus in a vector space. In fact, for two rational conjugates over the algebraic closure, a conjugating matrix differs from its Frobenius transform by an element of that centralizer, and Lang–Steinberg adjusts it to a rational conjugator. Use the unitary Frobenius \(F(A)=(A^{(q)})^{-T}\) in the unitary case, in coordinates with Hermitian form \(I\). The full-group class splits into at most \(n\) special-group classes, since determinants of scalar matrices already give all \(n\)-th powers in the cyclic determinant group. Projection can only reduce the count.

Choose Jordan block patterns and the permutation induced on the eigenvalues by \(u\mapsto u^{\epsilon q}\). There are boundedly many choices. An orbit of length \(j\) has \(O_n(q^j)\) possible initial values. For one orbit with multiplicity \(b\) at each eigenvalue the determinant fixes the power
\[
                    u^{b(1+\epsilon q+\cdots+(\epsilon q)^{j-1})},
\]
giving at most \(O_n(q^{j-1})\) choices after all other orbits are fixed. If one eigenvalue has already been specified, its entire orbit is fixed. Use the determinant on a different orbit if there is one. Otherwise there are only boundedly many choices. This proves both estimates, also when the specified eigenvalue is allowed to vary over a bounded list.

For \(d=n\) each projective class has relative size at least \(c_n q^{-(n-1)}\) for some \(c_n>0\). Indeed the full centralizer is a rational torus with order \(\prod_j(q^j-\epsilon^j)\) over the eigenvalue orbits, as follows by diagonalizing and imposing the Frobenius condition on the diagonal entries. Its determinant image contains the \(n\)-th powers in \(\Omega\). A projective centralizer can add at most \(n\) cosets before taking the central quotient, one per possible scalar twist. These facts give the stated bound.

### 2.2 From geometric parameters to distinct neighbors

Work first over an algebraic closure \(K\) of the field. Suppose the set of characteristic polynomials of \(x^{-1}g c g^{-1}\), with \(g\in\mathrm{GL}_n(K)\), has Zariski closure of dimension at least \(b\). Then \(X\) has at least \(c'_n q^b\) projective neighbors for all sufficiently large \(q\).

To see this, take \(b\) algebraically independent coefficient functions, possible by the transcendence degree of the algebra generated by the coefficients. Conjugation over \(K\) by \(\mathrm{SL}_n\) has the same image as by \(\mathrm{GL}_n\). In the linear case parametrize conjugators by a variable invertible matrix \(A\), multiplying it on the left by \(\operatorname{diag}((\det A)^{-1},1,\ldots,1)\). This is a dominant rational map onto \(\mathrm{SL}_n\), of bounded degree, taking valid \(\mathbb F_q\)-points into \(S\).

In the unitary case first set
\[
           A=(I+tH)(I+t^qH)^{-1},\qquad t\in\mathbb F_{q^2}\setminus\mathbb F_q,
\]
where \(H\) is Hermitian, expressed in \(n^2\) independent \(\mathbb F_q\) coordinates. These coordinates span all matrices after extension to \(K\). For instance, each off-diagonal pair uses the two vectors \((1,1),(t,t^q)\). The displayed fractional linear map is birational on matrices, by solving for \(H\). At valid rational parameters \(A^*A=I\), since both linear polynomials in \(H\) commute. Apply the same determinant adjustment, which is unitary because \(\det A\) has norm one. Both parametrizations have degrees bounded only in terms of \(n\), including in characteristic two.

The chosen coefficients remain algebraically independent rational functions of the parameters. Write them with a common denominator, including all excluded denominators in a nonzero polynomial \(D\) of bounded degree. If a polynomial in the \(b\) coefficients of total degree at most \(L\) vanishes at every valid rational parameter, clear denominators and multiply once more by \(D\) so that the resulting polynomial vanishes on the whole parameter grid. Its degree is at most \(B_n(L+1)\) for an absolute-in-\(q\) choice of \(B_n\). Take \(L=\lfloor q/(2B_n)\rfloor\) and \(q\) sufficiently large. A polynomial of degree less than \(q\) in each variable vanishing on this grid is zero, by repeated univariate interpolation. Algebraic independence now forces the original polynomial to be zero. Thus evaluation on the distinct outputs is injective on a vector space of dimension \(\binom{L+b}{b}\). Each projective class accounts for at most \(n\) characteristic polynomials. This proves the neighbor bound.

### 2.3 The geometric lower bounds

Write \(A=x^{-1}\), \(B=c\), and assume both are nonscalar. The following bounds are on the dimension in §2.2.

* At level \(d=n\) the dimension is \(n-1\).
* At level \(d<n\) it is at least \(d\) if \(A\) is nonsemisimple.
* At level \(2\le d<n\) with \(A\) semisimple it is at least \(d-1\). Moreover either it is at least \(d\), or there is a pair of eigenvalues \(\alpha\) of \(A\) and \(\beta\) of \(B\) whose eigenspace dimensions sum to more than \(n\). In that event every product has eigenvalue \(\alpha\beta\).

Here is a proof. We may conjugate the two factors independently, since a common conjugation has no effect on the characteristic polynomial. An invariant subspace of dimension \(m\) can be selected separately for each and put in the first \(m\) coordinates. Any variation obtained on the leading blocks with the quotient blocks fixed persists in the full polynomial, by multiplication by a fixed monic polynomial. We use two observations.

1. If two \(m\)-dimensional blocks can be put in relative position so that their common matrix centralizer consists only of scalars, their product has \(m-1\) independent characteristic coefficients. Indeed the differential of the product of the two conjugation maps, translated on the right to the identity, has image
   \[
        (1-\operatorname{Ad} A)M_m+
        \operatorname{Ad} A(1-\operatorname{Ad} B)M_m .
   \]
   Its annihilator under the trace pairing is the common matrix centralizer. Thus the rank is \(m^2-1\), the dimension of the fixed nonzero determinant hypersurface. The image is dense in this hypersurface. For an elementary justification, omit one matrix entry with nonzero cofactor at the given point. The differentials of the remaining entries are independent, hence these functions are algebraically independent by taking the lowest-degree term of any putative relation at the point. The omitted entry is determined on the cofactor chart. This yields density in that chart and hence in the irreducible determinant fiber. Characteristic polynomials there range densely over all monic polynomials with the specified constant term, by companion matrices.
2. For any nonscalar matrix, a prescribed off-diagonal entry of a generic conjugate is nonzero. Choose a vector which is not an eigenvector and use that vector and its image in a basis. Finitely many such nonempty open conditions can be imposed at once, since \(\mathrm{GL}_m(K)\) is irreducible.

For \(A\) semisimple with \(d\ge2\), take one eigenvector of each eigenvalue and a nonscalar invariant \(d\)-block of \(B\). Such a block exists by taking two distinct eigenvalues or the first two vectors of a nontrivial Jordan chain, then extending the invariant subspace in a triangular basis. The common centralizer is scalar for generic position by observation 2 and diagonality of the centralizer of the first block. This gives \(d-1\), including the top level.

For \(A\) nonsemisimple use a block of size \(d+1\) having a single block of size two and one vector for each other eigenvalue. Its centralizer is diagonal except for a possible entry at \(12\), with the first two diagonal entries equal. A generic nonscalar block of \(B\) forces every diagonal entry equal and that off-diagonal entry zero. Indeed compare the first two columns of the commutation equation in rows \(i\ge3\), using \(B_{i1}\ne0\). In size two the entry \(B_{21}\ne0\) suffices. This gives \(d\).

Suppose now that \(A\) is semisimple, \(2\le d<n\), and there is no eigenspace pair as in the third assertion. Then the minimal rank \(\min_\lambda\operatorname{rank}(B-\lambda I)\) is at least the maximum multiplicity of \(A\), in particular at least two.

For \(d\ge3\), choose a block of \(A\) of size \(d+1\) with exactly one double eigenvalue. Choose a \(B\)-block of this size of minimal rank at least two. To justify the latter choice, start with an invariant four-space having every eigenspace of dimension at most two. If there are at least three eigenvalues, take three distinct eigenvectors and extend by one dimension. With two eigenvalues of algebraic multiplicities at least two, take two dimensions from each. With multiplicities \(n-1,1\) the larger primary component has a nontrivial Jordan block, so take a three-space there including a chain of length two and include the other eigenline. With one eigenvalue, take a chain of length at least three and extend to four, or take two chains of length two. Extend the resulting four-space to size \(d+1\). Ranks of restrictions cannot decrease on extension.

In size \(m\ge4\), a matrix \(T\) of minimal rank at least two has a conjugate with upper-right \(2\times(m-2)\) block of rank two. For a proof choose \(u\) outside all eigenspaces and all images \(\operatorname{im}(T-\lambda I)\) for eigenvalues \(\lambda\). Put \(W=\langle u,Tu\rangle\). If \(Tv\in W+Kv\) for all \(v\notin W\), comparison with \(v+w\), \(w\in W\), forces \(TW\subseteq W\) since the quotient has dimension at least two. The induced map on the quotient is scalar \(\lambda\), whence \(\operatorname{im}(T-\lambda I)=W\) by the minimal rank bound, a contradiction. Thus \(u,Tu,v,Tv\) can be independent. Take a complement to \(\langle Tu,Tv\rangle\) containing \(u,v\) as the last \(m-2\) coordinates. This proves the rank assertion.

By openness also impose nonzero off-diagonal entries in the lower-right block. A matrix commuting with the chosen \(A\)-block consists of a \(2\times2\) block and a diagonal lower block. The latter must be scalar, and the rank-two rectangle forces the former to be the same scalar. This proves the dimension bound for \(d\ge3\).

For \(d=2\), if the minimal polynomial of \(B\) has degree at least three, take an invariant cyclic three-block of \(B\) and a nonscalar three-block of \(A\). The three distinct eigenvalue case and the Jordan \(2+1\) case with distinct eigenvalues were just handled by the generic commutation argument. For a single Jordan block of length three, the centralizer consists of \(aI+bN+cN^2\) for the standard upper shift \(N\). Comparing the first column in the commutation equation with a matrix having nonzero \(31\) entry gives \(b=c=0\). Otherwise the minimal polynomial of \(B\) is quadratic. Its largest eigenspace has dimension at least \(n/2\). Absence of the stated pair forces both multiplicities of \(A\) to be \(n/2\), and the maximum eigenspace dimension of \(B\) to be \(n/2\). Thus \(B\) has either two equal-sized eigenspaces or only length-two Jordan blocks at one eigenvalue. Use two separate two-blocks, each nonscalar in both factors. Each product trace varies independently with determinant fixed. Multiplying the two monic quadratics loses no dimension, since a given monic quartic has only finitely many monic quadratic divisors. This gives the two required parameters.

Finally, an eigenspace pair with dimensions summing to more than \(n\) intersects nontrivially in every relative position. This proves the asserted forced eigenvalue.

### 2.4 Matching the lower levels

Interchange \(1\) and \(C\). Process levels \(1,\ldots,n-1\) in order, always skipping used vertices. At the start of level \(d\ge2\) only \(O_n(q^{d-2})\) vertices have been used. At level one only the initial interchange has been made.

First treat semisimple vertices at this level with an eigenspace pair as above. They have \(d\ge2\). Fix one pair per vertex, taking actual lifts and the same \(B\) for every vertex. Each such \(X\) has \(\gg_n q^{d-1}\) neighbors and each has the specified eigenvalue \(\alpha\beta\) in a lift. By §2.1 at most \(O_n(q^{d-2})\) of these neighbors have level at most \(d\), counting level one by \(O_n(1)\). Discard these and the previously used vertices. Conversely a given remaining neighbor can serve only \(O_n(q^{d-2})\) such \(X\)'s. Its eigenvalues, allowing central scaling and division by an eigenvalue of \(B\), give a bounded list containing \(\alpha\), an eigenvalue of \(x^{-1}\). Double-counting edges from any subset now gives Hall's condition for large \(q\). Match all these vertices to distinct higher-level partners and interchange each pair.

Every other remaining vertex at level \(d<n\) has \(\gg_n q^d\) neighbors by §§2.2–2.3. Only \(O_n(q^{d-1})\) vertices have level at most \(d\) or have already been used, even during the current stage. Choose unused higher-level partners greedily and interchange. All estimates are uniform, so the finite number of stages requires only a threshold depending on \(n\).

### 2.5 Completing the top level

The remaining vertices all have \(d=n\). At most \(O_n(q^{n-2})\) vertices have been used. Every remaining vertex still has \(\gg_n q^{n-1}\) neighbors among them by §§2.2–2.3.

For clarity, the external character estimate used here is [Larsen and Tiep, *Uniform Character Bounds for Finite Classical Groups*, Theorem A](https://arxiv.org/pdf/2403.09046). It gives
\[
 \frac{|\chi(c)|}{\chi(1)}
 \le \chi(1)^{-a\log |C|/\log |G|}
\]
for an absolute \(a>0\). Uniformly for nonidentity \(C\), the right hand side tends to zero for nontrivial irreducible characters in fixed dimension. Indeed \(|C|\gg_n q^{n-1}\) by fixing a top-level \(X\) in §2.2 and counting the possible products with \(c^g\). Such \(X\) exist for large \(q\), for example diagonal matrices with distinct entries in \(\Omega\) of product one. Also \(|G|\le q^{2n^2}\). A nontrivial complex irreducible representation is faithful by simplicity. The groups contain the image of a determinant-one two-dimensional subgroup, with its upper unipotent subgroup isomorphic to \((\mathbb F_q,+)\) and torus acting by squares. In the unitary case use a hyperbolic plane, upper parameter \(b\) with \(b^q=-b\), and diagonal \((t,t^{-1})\) for \(t\in\mathbb F_q^*\). The unipotent subgroup survives projection. The orbit of a nontrivial additive character under these squares has at least \((q-1)/2\) members, all of which occur in the restriction if one does. This gives the required degree growth.

If an independent set of remaining vertices has union \(D\) of relative size \(p\), then \(DD\cap C=\varnothing\). Averaging right translation over \(C\) has norm at most \(\rho=\max_{\chi\ne1}|\chi(c)|/\chi(1)\) on mean-zero functions, by Schur's lemma and the regular representation. The inner product of the average of \(1_D\) with \(1_{D^{-1}}\) is zero because \(x^{-1}c'\in D\), \(x\in D,c'\in C\), would imply \(c'\in DD\). Subtracting constants gives \(p^2\le\rho p(1-p)\). Hence \(p=o_n(1)\). By the class size bound in §2.1 such a set contains only \(o_n(q^{n-1})\) vertices. If nonempty, even one of its vertices has more remaining neighbors than this. The independent-set criterion applied to the induced symmetric graph yields the final permutation.

This finishes the fixed-dimension argument. The dependence on \(n\) in the parameter and counting estimates prevents passage to arbitrary rank at fixed \(q\).
