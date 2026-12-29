# Projective deviations of rank two in the linear groups

**Round 3 theorem (paper proof).** Let \(n\ge4\), let \(q\) be any prime power, and let a target in \(\mathrm{PSL}_n(q)\) have a lift \(cD\in\mathrm{SL}_n(q)\) with \(c\in\mathbb F_q^\times\) and \(\operatorname{rank}(D-I)=2\). Then the class satisfies the inequality of Kourovka 19.12 for every normal subset. Together with [Round 2](linear_homology.md) this covers deviations of rank at most two from a nonzero ground-field scalar. Dimension three is already covered by [the earlier all-target result](type_A.md).

The proof below uses the weighted tree and capacity bounds of [linear_homology.md, §§1–3](linear_homology.md). It does not require the bounded Lie rank asymptotics. All matrices and similarity statements are over the ground field unless a field extension is explicitly specified. Use the ordinary product relation, so an edge means that for some representatives \(y=xD'\) with \(D'\) conjugate to the indicated normalized multiplier. Write \(\beta=\det D=c^{-n}\).

## 1. The two-dimensional action and the weights

On the image of \(D-I\) the action is an invertible \(2\times2\) matrix \(U\), of determinant \(\beta\). Its similarity type, together with the rank two condition, determines \(D\) up to similarity. For eigenvalues different from 1 the primary blocks are unchanged on taking this image. At 1 every Jordan block of size \(j\) is shortened by one, with zero sizes dropped, and the original dimension determines the missing singletons. Thus the possibilities are as follows.

* If \(1\) is not an eigenvalue of \(U\), use \(U\oplus I\), distinguishing scalar from nonscalar \(U\) at a repeated root.
* If \(\beta\ne1\) and \(1\) is an eigenvalue, use \(J_2(1)\oplus[\beta]\oplus I\).
* If \(\beta=1\) and \(1\) is an eigenvalue, use \(J_3(1)\oplus I\) or \(J_2(1)^{\oplus2}\oplus I\) according as \(U\) is nonscalar or scalar.

Here \(J_j(a)\) is a Jordan block of size \(j\) at \(a\), with upper adjacent entries one. The full linear centralizer of \(D\) has arbitrary determinant by scaling a singleton 1-block, except possibly in the last, square-zero case at \(n=4\). Hence all the other targets are unsplit under passage to special linear conjugacy.

Use the two slices of full linear classes with determinants \(1,\beta\), multiplying the right slice by \(c\) when projecting. As in [the weight proof](linear_homology.md), multiplication by \(Z=\{z:z^n=1\}\) acts on the labels. Let
\[
 e=\gcd(q-1,\text{all elementary-divisor exponents}),\qquad
 h=|\operatorname{Stab}_Z(X)|.
\]
There are \(e\) special linear classes in the full class, and the stabilizer acts by translations with image of order \(v\) on that cyclic set. There are \(e/v\) projective classes in the orbit and **each full label** in it has transport weight \(w=he/v\). The weight is at most the degree of any one of its invariant factors. For a stabilizing scalar \(z\), the determinant giving the translation is \(z^{\sum d_i(d_i-1)/2}\) or its inverse, modulo \(e\)-th powers, where \(d_i\) are the invariant-factor degrees. In particular \(e=1\) means there is only one projective class in the full orbit, even if \(h>1\).

For an unsplit target a weighted transport between these lists gives the required inequality. Project to pairs of scalar orbits, divide the flow by \(|Z|\), and average each witnessed edge over full linear conjugation. Margins become one on every actual projective class, since the conjugation action is transitive within each orbit of classes. This uses only nonnegative weights on true edges. We can equally work directly on the orbits with weight \(e/v\). For \(\beta=1\) we use this latter convention. In that case \(c\in Z\) and \(D^{-1}\) is similar to \(D\) by the list above. Thus all orbit edges are reversible. An orbit self-edge carries arbitrary remaining mass of the orbit, including when the witnessing conjugator has determinant different from one. Section 3.4 treats a potentially split target directly.

## 2. Turning a column change into a prescribed rank-two change

Suppose \(x^{-1}y=I+w\varphi\) has determinant \(\beta\), allowing \(\varphi=0\) when \(x=y\). Put \(u=xw\). Assume \(w,u,xu\) are independent. For a functional \(f\) put \(H=I+uf\), \(r=1+f(u)\ne0\). Direct multiplication gives
\[
 x^{-1}H^{-1}yH=(I+wg)(I+uf),\qquad
 g=(\varphi-fx)/r.
\]
Indeed \(x^{-1}H^{-1}x=I-wfx/r\), and \(f(xw)=r-1\). The displayed relative matrix has image of its deviation in \(\langle w,u\rangle\). Its restriction there is
\[
       \begin{pmatrix}
         \beta/r+g(u)f(w)&r g(u)\\
         f(w)&r
       \end{pmatrix}.                                          \tag{1}
\]
The following prescriptions are consistent by independence.

* For nonscalar \(U\) of trace \(\tau\) without eigenvalue 1, take \(r=1,\ f(w)=1,\ g(u)=\tau-1-\beta\). The last equation prescribes \(f(xu)\). Matrix (1) is nonscalar with the specified trace and determinant. Absence of 1 guarantees rank two.
* For \(U=\lambda I_2\) with \(\lambda\ne1\), take \(r=\lambda,\ f(w)=g(u)=0\). Since \(\beta=\lambda^2\), (1) equals \(\lambda I_2\).
* For \(\beta\ne1\) and eigenvalue 1, take \(r=1,\ f(w)=f(u)=0\) with \(f\ne0\). Then \(g(w)=\beta-1\ne0\), so \(g,f\) are independent and the deviation has rank two. Matrix (1) has eigenvalues \(\beta,1\).
* For \(x=y,\ \varphi=0\) and the \(J_3(1)\) target, take \(r=1,\ f(w)=1,\ f(xu)=0\). Now \(g=-fx\ne0\) vanishes at \(w,u\), while \(f(w)=1\). The deviation has rank two with a nontrivial unipotent action on its image.
* For \(x=y,\ \varphi=0\) and the two \(J_2(1)\) target, it suffices to have \(f\) vanishing on \(w,xw,x^2w\) with \(f,fx\) independent, and only \(w,xw\) need be independent in this case. Formula (1) is then the identity, and the deviation has rank two.

For the rank assertions, the two coefficient rows of the deviation are \(g+g(u)f,f\). For the first four cases any \(x=y\) of minimal polynomial degree at least three supplies such a \(w\) by rational canonical form, when the determinant condition is compatible. For a rank-one change in the **last column of a companion of degree \(l\ge3\)** one can always apply this argument after transposing. Indeed \(y^t-x^t=e_l\psi\) on the affected coordinates, and \(w=(x^t)^{-1}e_l\) is cyclic on that companion for \(x^t\), since the successive last-coordinate rows are independent through length \(l\). The transposed relative matrix is similar to the transpose of the original relative matrix. Transposing back preserves all similarity types, and the new \(y\) is still similar to the old \(y\).

## 3. Equal determinant, \(\beta=1\)

We work up to full linear conjugacy and central scaling as in §1, except as specified in §3.4. Interchange the identity with the given target when both have weight one, as they do for the unsplit targets below. When describing other orbits we omit this pair. In §§3.1–3.3 all orbits with minimal polynomial degree at least three have self-edges by §2. In §3.2 a subfamily of weight-one orbits is permuted by an involution. For the others, we use a self-edge or exchange the needed weight with a distinct partner admitting a self-edge. All other weight stays on self-edges.

The nonscalar matrices of minimal polynomial degree two have just three forms.

1. Semisimple with two distinct rational eigenvalues.
2. \(a\) times a unipotent with \(b\ge1\) blocks of size two and the rest singletons. Here \(a^n=1\).
3. A sum of \(b=n/2\) identical irreducible quadratic companions \(T\).

All semisimple orbits have weight one in the orbit convention. In form 2 the weight is one unless there are no singletons, when it is \(\gcd(2,q-1)\). In fact the scalar stabilizer is trivial for a single rational eigenvalue.

### 3.1 Nonscalar \(U\) with no eigenvalue 1

Here \(\tau=\operatorname{tr}U\ne2\). On a split pair \(\operatorname{diag}(a,b)\), choose a conjugate \(U'\) of \(U\) whose two diagonal entries \(d,\tau-d\) satisfy \(ad+b(\tau-d)=a+b\). This has a unique solution since \(a\ne b\). Use upper entry 1 and determine the lower by determinant one. The product has the same two eigenvalues and is similar to the original pair. For a unipotent block \(J_2(1)\) choose \(U'\) with lower entry \(2-\tau\), trace \(\tau\) and determinant one. Its product with the block has trace 2 and is nonscalar, hence similar to the block. These are self-edges, also after multiplying the input by a scalar.

For an irreducible companion \(T\) modify just one copy. Write \(T\) as multiplication by \(\theta\) on \(E=\mathbb F_{q^2}\). A map \(U':z\mapsto d z+e' z^q\) has trace \(\operatorname{Tr}d\) and determinant \(N(d)-N(e')\), as seen in the two embedding coordinates. The trace of \(S=TU'\) is \(\operatorname{Tr}(\theta d)\). These two traces specify \(d\) uniquely by nondegeneracy of the trace pairing. Use the norm onto the ground field, including zero, to impose the required determinant of \(U'\).

First prescribe \(\operatorname{tr}U'=\tau\), \(\det U'=1\), \(\operatorname{tr}S=\operatorname{tr}T\). Whenever \(U'\) is nonscalar this gives a self-edge because \(S\) is similar to \(T\). The only possible failure is \(U'=-I\) in odd characteristic, so \(\tau=-2\) and \(\operatorname{tr}T=0\). In this case prescribe a split \(S\) of the same determinant \(\delta=\det T\) and **nonzero** trace. For \(q\ge5\) choose \(u,\delta/u\) with \(u^2\ne-\delta\). For \(q=3\), irreducibility and trace zero force \(\delta=1\), and trace 2 works. Now \(U'\) cannot be scalar. Also \(S\) cannot be scalar, since that would make \(U'\) a multiple of \(T^{-1}\) of trace zero. Thus the partner has minimal degree four and cannot be the target, which has only rational eigenvalues in this exception. Its unique irreducible quadratic recovers the original orbit, compatibly with central scaling.

### 3.2 \(U=-I_2\) in odd characteristic

The target negates a two-space. On a split semisimple input with eigenvalues \(a,-a\), negate one copy of each, giving a self-edge. Suppose instead the two eigenvalues are \(a,b\) with \(a\ne\pm b\). If either multiplicity is exactly two, negate that whole pair. This is a permutation on these inputs, since it is an involution. When both multiplicities are two the two choices agree projectively because \(-I_4\) is central. Otherwise negate one copy of each of \(a,b\). In each sign pair of total multiplicity at least three the majority recovers the original sign, and for a singleton take the opposite sign. At least one multiplicity is at least three, giving minimal degree at least three in the output. This assignment is injective on scalar orbits. The two sign pairs distinguish these outputs from the target itself.

For a unipotent input up to scalar, negate exactly one two-block. The two eigenvalues have multiplicities \(n-2,2\), and the result still has a Jordan block of size two. It is of minimal degree at least three and determines the original by removing signs (equivalently, the total number of two-blocks suffices). The only case of input weight two has no singletons, and the partner still has weight two. At \(n=4\) its sign stabilizer can exchange the two blocks, but that exchange has determinant \(+1\), so \(v=1\).

For a repeated irreducible quadratic negate one copy of \(T\). Either \(-T\) is similar to \(T\), giving a self-edge, or the new minimal polynomial has degree four. The old polynomial is recovered by majority if there are at least three copies. With two copies the alternatives are equivalent up to the central scalar \(-1\). These partners with irreducible factors are separate from the other families.

### 3.3 One block \(J_3(1)\)

On a rational split input take three entries \(a,a,b\) with \(a\ne b\), and multiply there by \(I+E_{12}+E_{23}\), where \(E_{ij}\) are matrix units. The characteristic polynomial is preserved and a block \(J_2(a)\) appears, giving minimal degree at least three. Semisimplification recovers the input.

On a repeated irreducible companion \(T=\left(\begin{smallmatrix}0&-\delta\\1&t_0\end{smallmatrix}\right)\), take two copies and use \(I+uE_{12}+E_{23}\) with \(u\ne0\). The first diagonal block in the product has trace \(t_0+u\), the second remains \(T\). Choose \(t_0+u=1+\delta\), which differs from \(t_0\) by irreducibility. The new first block is split and nonscalar, the old irreducible is recovered uniquely, and the minimal degree is four.

If the unipotent type has a singleton, the factors \(x=I+E_{12}\) and \(y=I+E_{23}\) on three letters have ratio \(x^{-1}y\) of the desired type, so use a self-edge. With no singletons and at least three two-blocks, take three and multiply by
\[
                         I+E_{23}+E_{45}+E_{24}.
\]
The deviation has rank two, square of rank one and cube zero. The product has every upper adjacent entry nonzero, so combines the three blocks into a six-block. For \(n=4,\ q>2\) use \(I+E_{23}+uE_{12}\) with \(u\ne0,-1\), obtaining a four-block. For \(n=4,\ q=2\) write columns as binary integers with the top bit of the column **least** significant. The input, multiplier and product are
\[
                 (1,3,4,12),\qquad (1,8,5,3),\qquad (1,12,5,2).
\]
The multiplier deviation has successive ranks \(2,1,0\) and the product deviation has ranks \(3,2,1,0\). In all cases the partner has orbit weight at least \(\gcd(2,q-1)\) since all its block sizes are even. This is one projective full orbit of sources. Its partners have just one eigenvalue and a block of length at least four. They cannot equal the target or a previous partner in this case.

### 3.4 Two blocks \(J_2(1)\)

The inverse multiplier lies in the same special linear class even in dimension four, by changing the two adjacent Jordan entries to their negatives using a diagonal conjugator of determinant one. This target is reversible on actual classes.

In §2 the last construction works if the minimal degree is at least four. Use \(w\) with four independent successive vectors and \(f(x^3w)=1\) in addition to the required zeros. It also works whenever the second invariant factor has degree at least two. Take \(w\) generating the first summand, and \(f\) supported on the second summand with \(f,fx\) independent there. The conjugator has determinant one. If \(n=4\) and the target splits, for an unsplit input the necessary target half can always be selected by simultaneous full linear conjugation without changing the input class.

The remaining nonscalar matrices have largest invariant factor of degree 2 or 3 and all others of degree one. Since \(n\ge4\), those linear polynomials are all \(X-a\) for some \(a\). Thus the matrix consists of \(J_l(a)\), some \(a\)-singletons and possibly a cyclic summand \(B\) of dimension \(d\) prime to \(X-a\), with \(l+d\in\{2,3\}\). The following assignments use only this description.

* \(l=1,d=2\). Insert a rank-two upper off-diagonal block from the two-space into the \(a\)-space by right multiplication by the identity plus a square-zero map of rank two. The two diagonal blocks have disjoint spectra, so the product is similar to the input by the invertibility of \(B-aI\).
* \(l=3,d=0\). Up to scalar use \(x=J_3(1)\oplus[1]\) on four letters and multiply by \(I+E_{13}+E_{24}\). The output deviation has rank two, square of rank one and cube zero, giving a self-edge.
* \(l=1,d=1\) and \(l=2,d=1\). Pair these two forms for the same \(a\) and exceptional eigenvalue \(b\). Starting with \(a,a,a,b\), multiply by \(I+E_{12}+E_{34}\). This replaces two \(a\)-singletons with \(J_2(a)\), leaving the last two eigenvalues distinct. The matching respects scalar orbits and all endpoints are unsplit.
* \(l=2,d=0\). This is the projective transvection. Pair it with a four-block and otherwise singletons by multiplying \(I+E_{23}\) by \(I+E_{12}+E_{34}\). The output is regular unipotent on those four letters. If there is a choice of special linear classes in dimension four, choose a simultaneous conjugation giving the specified target half, and use that particular output class. There is only one input class of transvections.

It remains to justify self-edges on potentially split **inputs** when \(n=4\) and \(q\) is odd. A full label can split only if all elementary-divisor exponents are even. In the following upper block representatives the target
\(\left(\begin{smallmatrix}I&B\\0&I\end{smallmatrix}\right)\) with \(B\) invertible realizes either special linear class by choosing its determinant square class. Indeed conjugating the choice \(B=I\) by \(\operatorname{diag}(B,I)\) has determinant \(\det B\) and the centralizer determinants are precisely the squares.

1. For \(J_4(a)\), upper block multiplication preserves all adjacent upper entries if \(B\) is diagonal. Choose either determinant square class. Upper triangular Jordan matrices with the same nonzero adjacent entries and constant diagonal are conjugate by an upper unitriangular matrix, by the basis of successive powers of the deviation applied to the last vector.
2. For \(J_2(a)\oplus J_2(b)\) with \(a\ne b\) an arbitrary invertible upper off-diagonal block is removable by a determinant-one upper shear, since the diagonal spectra are disjoint.
3. For an irreducible quadratic squared, use \(\left(\begin{smallmatrix}T&I\\0&T\end{smallmatrix}\right)\) with \(T\) acting on \(E\) as multiplication by \(\theta\). Choose \(B:z\mapsto b z^q\). Its determinant \(-N(b)\) takes any nonzero value. The added block \(TB\) is a commutator \(TH-HT\) with \(H:z\mapsto h z^q\), by \(\theta-\theta^q\ne0\). Thus an upper shear again suffices.
4. With two equal rational blocks write the input, up to scalar, as \(\left(\begin{smallmatrix}I&A\\0&I\end{smallmatrix}\right)\), \(A\) invertible. For either square class take \(B=AM\) with \(\det M=d\ne0\) and \(\operatorname{tr}M=-d\), using a companion. Then \(\det(I+M)=1\). The change from \(A\) to \(A+B\) is effected by block diagonal conjugation of determinant one.

These constructions work for both target halves at the displayed representative and thus for both at every full conjugate. In particular the unused classes over the four-block and over the target have self-edges. Swap the identity with the designated target class, keep the exchanges above and use self-edges everywhere else. In the unsplit-target case the same conclusion follows with the orbit weights of §1. This completes \(\beta=1\).

## 4. Unequal determinants, \(\beta\ne1\)

Here \(q\ge3\), and the multiplier is unsplit. Use full-label weights \(w\). For reverse constructions take \(D^{-1}\) with determinant ratio \(\beta^{-1}\). A reverse ratio gives precisely the desired forward arrow after reversing the chosen pair of representatives.

### 4.1 Where the old tree still works

Recall the tree of [linear_homology.md](linear_homology.md). A node fixes the tail \(R=(P_2,P_3,\ldots)\) of the descending invariant factors, with top degree \(b=n-\deg R\) using total tail degree. If \(r=\deg P_2\), or 0 for an empty tail, then \(b\ge r\). For \(b>r\) the **total** weights at the node agree on the two sides, by counting simultaneous power and scalar stabilizer conditions on \(P_1/P_2\). A leaf \(b=r\) can have a single label \(P_1=P_2\) on at most one side. The parent is obtained by dropping the first polynomial of the tail.

For \(b\ge3\) the opposite lists within a node are still completely joined. They differ in only the last column of the top companion before applying §2. For a child of tail \((A,R)\) write \(d=\deg A,\ l=b-d\ge d\). Any label at this child with **\(l\ge3\)** can still use every opposite-side parent label of top \(AQ\) for monic \(Q\) of degree \(l\) and the appropriate determinant. Indeed the construction in [the earlier §2](linear_homology.md) changes only the last column on the degree-\(l\) summand to impose \(Q(y)u=w\) for the two old cyclic generators \(u,w\). This makes the new sum cyclic of polynomial \(AQ\). Apply the transpose version of §2 here as well.

The old bottom-up processing matches as much as possible within each node after processing its children. It sends the absolute **subtree imbalance** to the parent on completely available edges of the indicated kind. For \(b\ge5\) every child has \(l\ge3\). The capacity proof in [the earlier §3](linear_homology.md) continues to apply there without change once we process the bottom levels without moving weight between different subtrees rooted at top degree 4 or above. In particular each incoming load is bounded by the sum of the leaf weights on its side in that subtree. The root has zero total imbalance by multiplication by \(c\). We detail the entire replacement for \(b\le4\).

### 4.2 Scalars and linear tails

Write \(A_a=X-a\). A scalar label \(aI\) at top degree 1 must go to \(aD\) on the other side (or \(aD^{-1}\) from the right). Its weight is one. For nonscalar \(U\) the output is cyclic on three letters with top divisible by \(A_a\), and has tail \(A_a^{[n-3]}\), where brackets denote a list of repeated invariant factors. It lies at the degree-3 ancestor of this scalar. For \(U=\lambda I_2\), \(\lambda^2=\beta\ne1\), the output has top two factors both \(A_a A_{\lambda a}\) and tail \(A_a^{[n-4]}\), replacing \(\lambda\) by its inverse in reverse. It is a degree-2 leaf under the degree-4 ancestor of the scalar. It has weight one since \(a\ne\pm\lambda a\). These outputs are distinct for distinct scalars on a given side. For the scalar-plane case with \(n=4\) this uses \(\lambda^2\ne1\). Reserve these edges and remove both endpoints.

A degree-2 node with linear tail \(A_a^{[n-2]}\) has just one label on each side, both of weight one. After division by \(a\), these are nonidentity rank-one changes of \(I\) with determinants \(r\) and \(s=\beta r\), including a transvection if the determinant is one. For nonscalar \(U\), take
\[
     x/a=I+e_1 f,\quad y/a=I+e_2 g,\quad
     f=(r-1,1,0,\ldots),\quad g=(1+rs-r\tau,s-1,1,0,\ldots),
\]
where \(\tau=\operatorname{tr}U\). The rows are independent so \(y-x\) has rank two. The relative action on the first plane has trace \((1-f_2g_1)/r+s=\tau\), determinant \(s/r\) and nonzero upper entry \(-s/r\). This matches the labels within the node.

For \(U=\lambda I_2\), send both labels separately to opposite-side degree-3 parent labels. For the forward assignment take three letters with \(x/a\) of type \((1,1,r)\) diagonal if \(r\ne1\). Multiply by a conjugate of \(\operatorname{diag}(1,\lambda,\lambda)\) with an optional upper entry in position \((1,3)\). The product has eigenvalues \(1,\lambda,\lambda r\). If \(\lambda r=1\) use a nonzero upper entry, making the product cyclic. Otherwise it is already cyclic. If \(r=1\), take \(x/a=[1]\oplus J_2(1)\) and multiply by \([1]\oplus\lambda I_2\). All products are cyclic on these three letters and have \(a\) as an eigenvalue after restoring the scale. The reverse assignment uses \(\lambda^{-1}\). Exactly one label on each side of this parent is consumed, so no imbalance is introduced there.

Thus degree-3 nodes with scalar tails can match all remaining mass internally except for at most one unit from a scalar reservation when \(U\) is nonscalar. Send any such excess to the degree-4 parent with top \(A_a Q_3\), \(Q_3\) irreducible of degree three and prescribed determinant. Such a polynomial exists by the norm bound of [linear_homology.md, §3](linear_homology.md). Distinct \(a\) give distinct tops. When the degree-3 tail begins with a quadratic or cubic there is no child of smaller top degree, so use the old internal and upward rules. In particular no other degree-3 child can transfer to a degree-4 parent, since this would require dropping a linear first tail factor.

### 4.3 The quadratic leaves

The remaining degree-2 leaves are \((P,P,R)\) with \(P\) monic quadratic, \(P(0)\ne0\), and each tail factor dividing \(P\). Write \(T\) for its companion. These leaves need parent tops of degree four. We will always use a top \(PQ\) with \(Q\) quadratic, hence never compete with the cubic choices above. The same argument applies on either side with the appropriate ratio.

**Scalar action \(U=\lambda I_2\).** Replace the two companions by
\[
                \begin{pmatrix}\lambda T&F\\0&T\end{pmatrix}.
\]
The ratio from \(\operatorname{diag}(T,T)\) is similar to \(\operatorname{diag}(\lambda I_2,I_2)\) for every \(F\). Choose \(F\) so the displayed matrix is cyclic. This is always possible, since the cyclic polynomial module of polynomial \(PQ\) has a submodule with polynomial \(Q\) and quotient of polynomial \(P\), where \(Q(X)=\lambda^2P(X/\lambda)\). This works even when the factors overlap.

The parent has at least the leaf weight. In fact a nontrivial \(e\) or \(h\) divides two and the corresponding square or sign invariance persists on \(PQ\) and the remaining tail. If \(e=h=1\) the claim is immediate. If \(h=2\) then \(e=1\) at the leaf and \(w_{\rm parent}\ge h_{\rm parent}\ge2\). If \(e=2\), the parent has \(e_{\rm parent}\ge2\) and \(w_{\rm parent}\ge e_{\rm parent}\), since \(v\le h\).

If \(R\) contains a quadratic, it determines \(P\). If it starts with \(A_a\), cancel \(A_a A_{\lambda a}\) from the top. The remaining unordered pair \(b,\lambda b\) determines \(b\) since \(\lambda^2\ne1\). Thus collisions are possible only at \(n=4\). Even there, equality of two tops means the difference of the two root multiplicity functions of the quadratics changes sign on multiplication by \(\lambda\). All roots are nonzero. A nonzero difference requires even order of \(\lambda\), and the positive mass of the difference is at most two, so that order must be four. In that case the two inputs have root pairs \(a,-a\) and \(\lambda a,-\lambda a\), in the algebraic closure. Each leaf has \(h=2,e=1\) and weight two. The common cyclic top is invariant under the order-four group, of weight four. There are only these two possible leaves at that top, so the capacity is sufficient.

**Nonscalar action.** Put \(\delta=\det T\), and take \(U'\) similar to \(U\) so that \(S=TU'\) is nonscalar of prescribed characteristic polynomial \(Q\), with \(\det S=\delta\beta\). The following choices of \(\operatorname{tr}S\) are available.

* With distinct rational eigenvalues of \(T\), all traces work by specifying the diagonal of \(U'\) and choosing upper entry 1 as in §3.1.
* With \(T\) similar to \(J_2(a)\), every trace other than \(a\operatorname{tr}U\) works by prescribing a nonzero lower entry.
* With \(P\) irreducible, at least \(q-2\) traces work. Use the calculation over \(E\) in §3.1, now with \(\det U'=\beta\). Exclude the at most two \(d\)'s with \(\operatorname{Tr}d=\operatorname{tr}U\) and \(N(d)=\beta\). For the rest \(e'\ne0\), ensuring that neither map is scalar.

Replace the two companions by
\[
                           \begin{pmatrix} S & F\\ 0&T \end{pmatrix}.   \tag{2}
\]
Its ratio from the old pair is \(\left(\begin{smallmatrix}U'&T^{-1}F\\0&I\end{smallmatrix}\right)\). If 1 is not an eigenvalue of \(U'\), every \(F\) gives the desired rank and type. Otherwise we must avoid those \(F\) whose image after \(T^{-1}\) lies in \(\operatorname{im}(U'-I)\), a subspace of codimension two in the four-dimensional space of \(F\)'s. This gives rank two and eigenvalues \(1,\beta\) on the moving plane, which suffices.

For cyclicity of (2), for each common eigenvalue of \(S,T\) over the algebraic closure, take a nonzero left eigenvector \(v\) of \(S\) and a nonzero right eigenvector \(w\) of \(T\). We require \(vFw\ne0\). Indeed the two diagonal matrices are cyclic, and this condition prevents a second eigenvector lifting \(w\). It is a nontrivial linear condition even on ground-field matrices, as can be seen on matrix units. Thus at most \(2q^3+q^2<q^4\) choices are excluded since \(q\ge3\). This proves existence of the edge to the cyclic parent top \(PQ\).

Here are the capacities for these nonscalar choices.

1. When \(R\) starts with \(P\) the child is determined. Its weight is at most two. There are at least two choices from the trace rules if \(q\ge4\). For \(q=3,\ \beta\ne1\) forces \(n\) odd, giving weight one, so one choice suffices.
2. When \(R\) starts with \(A_a\), \(P\) splits, and the weight is one. Take \(Q\) irreducible. This makes the child recoverable as the split portion. There are at least \(\lceil(q-1)/2\rceil\) irreducibles with the desired determinant, with at most one trace excluded. For \(q=3\) the only potential exclusion is for \(P=(X-a)^2\). In that case \(\delta\beta=-1\) and both traces \(1,-1\) give irreducibles.
3. At the root \(n=4\), choose irreducible \(Q\) for split \(P\) and any admissible \(Q\) for irreducible \(P\). If \(\beta\ne-1\), there is no ambiguity of the child. A second distinct possible quadratic child divisor of \(PQ\) would have to be \(Q\) itself, since at least one factor is irreducible. That would require \(\det(Q)^2=\delta^2\), contradicting \(\beta^2\ne1\). Here \(\det(Q)\) denotes its companion determinant. For odd \(q\), nontrivial fourth powers require \(q\ge7\), so the split choices number at least two and the irreducible choices at least \(q-2\). For even \(q\ge4\) the leaf weight is one, so a single choice suffices.
4. If \(n=4,\ \beta=-1\ne1\), then \(-1\) is a fourth power and \(q\ge9\). A split child has at least three choices and may take up to \(2/3\) at each. An irreducible child has at least seven and may take up to \(1/3\) at each. At most two children can claim a top, and at most one can be split, since split children chose irreducible complements. These capacities give at least two per child without exceeding one at any top.

This exhausts the quadratic leaves.

### 4.4 Returning to the old tree

Within each degree-4 node all the incoming choices are disjoint or have the capacity sharing just proved. The node can match what remains internally and send its excess on either side upward by the old rule. All the special edges used below degree five either lie within one such subtree or below a node of larger top degree when the path skips degree four. In particular scalar reservations with a degree-2 leaf join two descendants of the **same** degree-4 node with tail \(A_a^{[n-4]}\). No subtree rooted at degree at least four has its imbalance altered by the special internal matches. For larger top degrees apply §4.1. The zero total imbalance finishes the weighted transport and the projective projection proves the claim.

The calculations at small top degrees, the orientation of the relative matrices, and the rank conditions are tested separately in [check_rank_two.py](check_rank_two.py) and [the weighted tree check](check_rank_two_tree.py). The proof for unbounded dimension uses the arguments here, not extrapolation from those tests.
