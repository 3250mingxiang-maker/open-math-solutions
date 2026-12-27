# Kourovka 21.26 — simultaneous minimal Sylow intersections

**Status: PARTIAL_PROGRESS.** I have neither a general proof nor a counterexample. The strongest solvable-group results are paper arguments in §§3 and 11–13. Sections 8–9 give the finite computations, and §10 identifies exactly which statements Lean checked.

## 1. Scope and results

Write \({}^xH=xHx^{-1}\) and \(I(P,x)=P\cap{}^xP\). The local reference file and [Kourovka 21.26, printed page 187](https://arxiv.org/pdf/1401.0300v52#page=187) agree. In the checked-out Mathlib, `Order/Defs/Unbundled.lean` defines `Minimal P x` by membership in \(P\) and the implication \(P(y),\,y\le x\Rightarrow x\le y\). Subgroup order is inclusion. `Subgroup.mem_inf`, `Subgroup.mem_map` and `MulAut.conj_apply` give precisely \(I(P,x)\). `Sylow` is a maximal \(p\)-subgroup, and `Nat.mem_primeFactors` gives the distinct primes dividing the positive group order. `FormalConjecturesUtil` imports these definitions. There is no minimization of the product or sum of the orders. In §8 an explicit example has minimal intersections of two different orders.

Here are the partial results I obtain. No priority claim is intended.

* In a **finite solvable group**, any two minimal intersections for distinct **odd** primes centralize one another, even when chosen independently. The synchronization problem restricted to all odd primes has a positive answer in every such group. This allows the ambient group to have even order.
* The **full** conclusion holds for a solvable group if it has a chief series in which every odd chief factor over \(\mathbb F_r\) has dimension at most seven, has prime dimension, or has dimension at most eleven when \(r=3\). There is **no bound on 2-chief dimensions**. It also holds for every solvable group of order **strictly less than 675,000,000**. The proof in §§11–13 uses §§2–5 and the small 2-group estimate in §6. It does not require the group enumerations.
* Separate estimates for arbitrary translated linear actions give the intermediate solvable bounds of 1,080,000 in §6 and 4,148,928 in §9, both strict. The latter uses two finite subgroup calculations. These local estimates do not require the extra irreducibility and projection hypotheses used in §11.
* Any nilpotent normal subgroup can be placed below a quotient admitting simultaneous intersections equal to the prime cores. This gives, in particular, all finite metanilpotent groups, with no order restriction. A separate gluing result applies above a normal subgroup with the translated property if the quotient admits simultaneous trivial intersections. See §7.
* An exact catalog calculation and small-order arguments cover **all finite groups of order at most 1,000**, conditional on the usual completeness of the Small Groups Library. The calculation includes groups that are not solvable. The worst fraction of successful conjugators in the enumerated part was \(180/720\).

[Lisi–Sabatini](https://arxiv.org/pdf/2505.21222) pose the synchronization conjecture and give, among other results, the two-prime case. [Burness–Huang](https://arxiv.org/abs/2508.03479) and [Huang–Lisi–Rizzoli–Sabatini (HLRS)](https://arxiv.org/pdf/2609.28403) cover simple groups. HLRS Theorem 1.1 assumes solvability and the existence of core intersections for every prime in every quotient. I use a strengthening already implicit in their proof of Proposition 2.3, rederived below. The arguments here also treat quotients where a core intersection is impossible. I use standard finite group facts including Sylow conjugacy, Schur–Zassenhaus, Maschke's theorem and elementary finite-field representation theory.

## 2. Lifting through an elementary abelian section

It helps to let the two Sylow families vary independently. For each prime \(p\) under consideration take \(P_p,R_p\in\operatorname{Syl}_p(G)\) and write
\[
 I_p(x)=P_p\cap{}^x R_p .
\]
As \(x\) varies, the range for one prime is independent of \(R_p\). This assertion alone does not give synchronization for different primes.

Use the following stronger assertion for a set of primes. Given individually attainable targets \(T_p\), there are \(x\in G\) and \(h_p\in P_p\) with
\[
                     I_p(x)\ \le\ {}^{h_p}T_p . \tag{1}
\]
It suffices to prove this for minimal targets, by descending in each finite range. The range is invariant under \(P_p\)-conjugation. For minimal targets, inclusion in (1) forces equality and proves the desired minimality. We may include extra primes with trivial Sylows.

Let \(A\lhd G\) be elementary abelian of characteristic \(r\), \(\pi:G\to Q=G/A\), and use bars for images. For a fixed \(x\) put
\(J_p=\overline P_p\cap{}^{\bar x}\overline R_p\).
If \(p=r\) then \(I_p(ax)=\pi^{-1}(J_p)\) for every \(a\in A\), since both Sylows contain \(A\). If \(p\ne r\), projection on \(P_p\) is injective and for some \(t_p\in A\)
\[
                 \pi(I_p(ax))=C_{J_p}(a+t_p)\qquad(a\in A). \tag{2}
\]
Indeed the restrictions of \(P_p\) and \({}^xR_p\) over \(J_p\) are two complements to \(A\) in \(\pi^{-1}J_p\). They are conjugate by some \(t_p\in A\). Lifts of \(j\in J_p\) from the first complement and its translate coincide precisely when \(j\) fixes the translating vector. Conjugation on \(A\) factors through \(Q\). This also proves that every vector on the right occurs for the fixed coset. It does not assume that \(G\) splits over \(A\).

**Descent of one target.** For a minimal \(T_p=I_p(y_p)\), choose a minimal quotient intersection \(L_p\) contained in \(\overline P_p\cap{}^{\bar y_p}\overline R_p\). For \(p=r\) the latter is already minimal. For \(p\ne r\) let \(w_p\) be the vector from (2) for \(y_p\). Then
\[
                    \pi(T_p)=C_{L_p}(w_p). \tag{3}
\]
In fact \(C_{L_p}(w_p)\le\pi(T_p)\), and it is attained by taking a quotient witness for \(L_p\) and using (2) there. This lifts to containment inside \(P_p\) by injectivity, so minimality proves equality. The same reasoning shows that \(C_{L_p}(w_p)\) is inclusion-minimal among the vector stabilizers in \(L_p\). The projection of the original intersection need not itself be a minimal quotient intersection.

**Simultaneous step.** Apply (1) in the quotient to the \(L_p\). The resulting \(J_p\) equal conjugates \({}^{b_p}L_p\) with \(b_p\in\overline P_p\). Transport \(w_p\) by \(b_p\) to \(u_p\). It is enough to solve
\[
    C_{J_p}(a+t_p)\ \le\ {}^{k_p}C_{J_p}(u_p),\qquad k_p\in J_p,\quad p\ne r. \tag{4}
\]
Indeed \(k_p b_p\) lifts in \(P_p\), and we can compare subgroups there via projection. The prime \(r\) is already settled. In (4) we may work with the linear images of \(J_p\), pulling back stabilizers and lifting conjugators through the image maps.

## 3. Linear facts and the odd-prime theorem

### 3.1. Regular orbits of odd prime-power groups

A regular vector for a faithful action has trivial stabilizer. Let \(p\) be odd and prime to a finite field size \(s\). Put \(e=\operatorname{ord}_p(s)\), \(m=\lfloor d/e\rfloor\), and \(c=(s^e-1)_p\), the \(p\)-part. A Sylow \(p\)-subgroup of \(\mathrm{GL}_d(s)\) is
\[
            (C_c)^m\rtimes U,\qquad U\in\operatorname{Syl}_p(S_m),
\]
on \(m\) copies of \(\mathbb F_{s^e}\), fixing the leftover dimensions. The \(C_c\)'s act by scalars. This follows by comparing orders using \(v_p(s^{ej}-1)=v_p(s^e-1)+v_p(j)\) in the formula for \(|\mathrm{GL}_d(s)|\).

If \(k=(s^e-1)/c\ge2\), choose nonzero coordinates with coset labels in \(\mathbb F_{s^e}^*/C_c\) breaking all nonidentity permutations of \(U\). Two labels suffice. On \(p^a\) points take the iterated cyclic wreath group. Starting with two inequivalent free colorings of a single point, form \(p\) blocks of the two types in multiplicities \(1,p-1\), and then \(p-1,1\). These colorings are free and inequivalent because \(p\) is odd. Use independent blocks for the base-\(p\) digits of \(m\), whose groups together have the full \(p\)-part of \(m!\). Thus a regular vector exists for the Sylow and every subgroup. This applies whenever \(s\) is odd. It also applies when a second prime divides \(s-1\). In any characteristic \(m<p\) suffices without the two-label condition.

For a possibly unfaithful action a vector regular for the image has stabilizer equal to the kernel. A finite abelian \(p\)-group acting coprimely always has such a vector, since on each irreducible summand its image acts by field scalars and one can choose nonzero components.

### 3.2. Simultaneous translated stabilizers for commuting actions

Suppose the \(J_p\), for distinct \(p\ne r\), have commuting images on \(A\). Then (4) holds with every \(k_p=1\), for arbitrary targets. The argument is the componentwise containment step in [HLRS, proof of Proposition 2.3, equations (2.1)–(2.3)](https://arxiv.org/pdf/2609.28403#page=3). Here is a proof for clarity.

Work on one irreducible summand \(W\) of the product of the images. The action is coprime, and intersecting the componentwise stabilizers gives the assertion on \(A\). Take the endomorphism field \(E\) of \(W\) and write \(s=|E|\). Over \(E\) the representation is absolutely irreducible. Indeed the endomorphism division ring is finite, hence a field, and the image of the group algebra is the full endomorphism algebra over that field by the simple-module form of Artin–Wedderburn. The commuting simple factors of the acting algebras give a tensor decomposition
\(W=\bigotimes_{i=1}^l U_i\) over \(E\), omitting trivial actions. To see this, each factor algebra is semisimple with center contained in the center of the full matrix algebra, so is itself a full matrix algebra over \(E\). Their tensor product maps onto the full algebra and is simple. The simple module is therefore the tensor product of the natural modules. Each nontrivial \(p_i\)-group image has a central scalar of order \(p_i\), so \(p_i\mid s-1\) and \(l<s\). The trivial case is immediate.

View a tensor as a matrix \(M_i\) with rows indexed by a basis of \(U_i\) and columns by the other factors. Its stabilizer in group \(i\) fixes each column. When all row counts are at most their corresponding column counts, select a maximal row minor of each \(M_i(X+t_i)\). Their product is nonzero, of degree at most \(l\) in each tensor entry. It has a nonzero value over \(E\), by induction on the number of variables. Each resulting matrix has full row rank.

Otherwise only one matrix, say the first, has more rows than columns. Take a full column rank matrix \(D\) of that shape whose column space contains the columns of \(M_1(u_1)\). Set \(M_1(X+t_1)=DB\) for a square variable matrix \(B\). Invertible \(B\) gives the necessary containment for group 1. The tensor with first matrix \(D\) has all other matrices of full row rank, since a nonzero functional killing one such matrix would give a nonzero vector in the kernel of \(D\) by tensoring with other functionals. Select minors witnessing these ranks. The corresponding minors for \(X+t_i\) are nonzero polynomials in \(B\) since their leading homogeneous parts are nonzero at the identity. Each entry of \(B\) changes the tensor along a pure tensor, so each minor has degree at most one in that entry. Multiply by \(\det B\) and specialize as before. This proves (4) without requiring any prescribed stabilizer to be trivial.

### 3.3. Minimal intersections at two odd primes commute

**Lemma.** In a finite solvable group, let \(D_p,D_q\) be independently chosen minimal Sylow intersections at distinct odd primes. Then \([D_p,D_q]=1\).

Induct on order with a minimal normal elementary abelian \(A\) of characteristic \(r\). The projections lie in commuting minimal quotient intersections \(L_p,L_q\) by (3) and induction. Hence the commutators lie in \(A\).

If \(r\) is odd, at least one of \(p,q\) differs from \(r\), say \(p\). Section 3.1 and minimality in (3) imply that \(D_p\) centralizes \(A\). For \(x\in D_p,y\in D_q\), the element \(c=x^{-1}yxy^{-1}\) lies in \(A\) and commutes with \(x\). Raising \(xc=yxy^{-1}\) to \(|x|\) gives \(c^{|x|}=1\), so \(c=1\).

If \(r=2\), split \(A\) into irreducible summands for \(L_p\times L_q\). On a summand where both act nontrivially the endomorphism field contains scalars of orders \(p\) and \(q\), by the central element argument in §3.2. Section 3.1 over this field gives a vector regular for the \(p\)-image. Replace only this component of \(w_p\) in (3) by that vector. The stabilizer can only decrease, so minimality forces \(D_p\) to act trivially on the summand. The same applies to \(D_q\). Consequently on **every** summand at least one of the two projected subgroups acts trivially. In \(\langle A,D_p,D_q\rangle\) quotient by the sum of the other summands, which is normal in this subgroup. The preceding coprime commutator argument in that quotient kills the corresponding component of \(c\). All components vanish. This proves the lemma.

**Consequence.** For any set of odd primes in a finite solvable group, (1) holds, in fact with exact prescribed minimal intersections. Induct on order. At every elementary abelian step all the relevant \(J_p\) commute by the lemma in the quotient, so §3.2 permits \(k_p=1\) and by the exact inductive hypothesis one takes \(b_p=1\). For the full set of primes, this also deals with **every characteristic-two lifting step**, since the Sylow 2 condition is then automatic once the quotient has been handled.

## 4. Lifting in small dimensions over odd prime fields

Here \(V=\mathbb F_r^d\) with \(r\) an odd prime. The local statement (4) holds for **arbitrary** linear \(p\)-groups in dimensions \(d\le3\), and also for \(r=3,\ d\le5\). No simultaneous triangularization of the different groups is assumed. We give details because translated constraints on independent representations can behave differently from constraints in a single common basis.

### 4.1. Dimension three

It suffices to prove the three-dimensional case since one can add trivial coordinates and project the answer. For each odd prime \(p\ne r\), ask for regularity in an enclosing Sylow \(p\)-subgroup of \(\mathrm{GL}_3(r)\). An action with trivial image has no constraint. In the notation of §3.1, the loss in proportion for \(e=1\) is at most \(3/r\), plus \(1/k^2\) if \(p=3\). Indeed the three scalar coset labels must not all coincide when a 3-cycle is present. For \(e=2,3\) the losses are \(r^{-2},r^{-3}\), respectively. All are invariant under translation. We use a union bound on these losses, with the separate treatment of \(r=7\) below.

For the 2-group \(D\) use its own basis. A Sylow 2-subgroup preserves a plane and a complementary line, acting on the latter by the 2-part of the scalar group. This follows from \([\mathrm{GL}_3(r):\mathrm{GL}_2(r)\times\mathrm{GL}_1(r)]=r^2(r^2+r+1)\), which is odd. We may place \(D\) in such a Sylow. Work in coordinates relative to the 2-translation, and take the line coordinate nonzero. The remaining stabilizer computation is in the subgroup of \(D\) fixing the line pointwise, viewed as a group \(H\) on the plane. It is enough there to attain a stabilizer contained in an \(H\)-conjugate of the stabilizer of the target's plane component. This also works if the target's line component was zero.

* For \(r\equiv1\bmod4\) the plane Sylow is \((C_u)^2\rtimes C_2\) with \(u=(r-1)_2\), interchanging scalar coordinates. Put \(k_2=(r-1)/u\). If \(k_2>1\), two nonzero entries in different scalar cosets give a regular vector. Including the line we get fraction at least \((1-1/r)^3(1-1/k_2)\). If \(k_2=1\), take all nonzero scalar multiples of the target's plane vector, replacing a zero target by any nonzero vector. This gives at least \((r-1)^2/r^3\).
* For \(r\equiv3\bmod4\) put \(u=(r+1)_2\) and \(k_2=(r+1)/u\). On \(\mathbb F_{r^2}\) a plane Sylow consists of the scalar group of order \(2u\) extended by \(z\mapsto z^r\). Both descriptions of plane Sylows follow by order comparison. A nonzero \(z\) can have a nontrivial stabilizer only through \(z\mapsto c z^r\) with \(c=z^{1-r}\). The latter parameter ranges uniformly over the norm-one group \(U\) of order \(r+1\), one parameter per projective direction. Its intersection with the scalar group has size \(u\). If \(k_2>1\) we get regular fraction at least \((1-r^{-2})(1-r^{-1})(1-1/k_2)\).
* If \(k_2=1\) in the second case, at least half the plane directions work for \(H\), with **every** nonzero multiple allowed. In fact the parameters of reflections in \(H\) fixing nonzero vectors form either the empty set or a coset of \(H\cap U\). Unless this is all of \(U\), at least half the directions are free. Otherwise \(H\) contains \(U\). Its orbit on the target direction has size at least \((r+1)/2\), because \(U\) meets \(\mathbb F_r^*\) in order two. A zero target allows every direction. The guaranteed fraction is \((1-r^{-2})(1-r^{-1})/2\).

For small \(r\ne7\), the following rational bounds follow directly from the preceding formulas. The loss column counts only odd primes other than \(r\).

| \(r\) | 2-condition fraction at least | Total odd loss at most |
|---:|---:|---:|
| 3 | 8/27 | 1/27 |
| 5 | 16/125 | 6/125 |
| 11 | 800/1331 | 376/1331 |
| 13 | 1152/2197 | 10533/35152 |
| 17 | 256/4913 | 18/4913 |
| 19 | 5184/6859 | 11271/27436 |
| 23 | 7744/12167 | 1612/12167 |
| 29 | 18816/24389 | 2583/24389 |

For \(r\ge31\) with \(r-1\) a power of two there are no odd scalar primes. After multiplication by \(r^3\) the loss is bounded by
\(r\log_3(r+1)+\log_3(r^2+r+1)<(r-1)^2\).
For all other \(r\ge31\) the 2-condition fraction is at least \(\tfrac12(30/31)^3\). The odd loss is at most
\[
 \max\{1/4+3/31,\ 1/16+9/31\}+4/31^2+7/31^3
 =170271/476656 < \tfrac12(30/31)^3 .
\]
Indeed if the 3-scalar coset count is two, 3 is the only odd scalar prime. Otherwise the extra loss is at most \(1/16\). The counts of odd primes of orders \(e=1,2,3\) are bounded by \(\log_3(r/2),\log_3(r+1),\log_3(r^2+r+1)\), respectively. Divide these by \(r\) and bound by \(3/31,4/31,7/31\), respectively, using monotonicity for \(r\ge31\). This also implies the displayed power-of-two case.

### 4.2. Geometry over \(\mathbb F_7\)

Only 3 and 19 occur besides 2 and 7. Relative to the 2-center the available set contains four planes through a common axis, with that axis and the complementary plane deleted. This follows from the half-direction argument. Relative to the 3-center, in a possibly unrelated basis, the free set is the union of 27 punctured lines. Its directions are the projective triples with all coordinates nonzero and with cubes not all equal. Indeed there are \(6^2\) directions of full support and \(3^2\) monochromatic ones. Prime 19 excludes at most one point.

If any of the four planes misses the 3-center, at most eight of the 27 directions are parallel to it. The others give at least 19 different points in that plane. Deleting the two lines costs at most 13, leaving at least six.

Otherwise the 3-center lies on the common axis. At most two of the four planes can be coordinate planes for the 3-basis. On any other plane at least three of its eight projective directions are good. To verify this, a projective line other than a coordinate line with equation involving only two coordinates meets the zero-coordinate locus in two points and has at most three monochromatic full-support points. With three nonzero coefficients the zero-coordinate locus costs three points. Normalize the last coordinate to one. The other two monochromatic coordinates lie in \(M=\{1,2,4\}\). The equation \(ax+by+c=0\) has at most two solutions in \(M^2\), since three would imply \(aM=-c-bM\), impossible by summing elements as \(3c\ne0\). Thus at least three directions remain. Removing the axis loses at most one direction and the other deleted line removes at most one point per surviving direction. This is more than enough for 19.

As an independent check, `rank3_gpu.py` used integer CUDA matrix products to count the intersections for every choice of axis, complement, four directions and shift with the 3-basis fixed. The \(57\cdot49\cdot70\cdot343=67{,}059{,}930\) counts had minimum 24 and maximum 126. A small selection in every batch was independently recomputed by NumPy, and the total and the minimizer were checked. See `rank3_gpu.json`. This check allows all four-direction subsets, including ones not needed in the proof.

### 4.3. Dimensions four and five over \(\mathbb F_3\)

Center the 2-condition at zero. Its acceptable set, allowing conjugation by the acting 2-group \(D\), is symmetric under sign and spans \(V\). In fact decompose into irreducible \(D\)-summands, replace any zero target components by nonzero vectors, then vary signs independently and take the \(D\)-orbits. Changing a formerly zero component only shrinks the stabilizer. Subtracting two sign choices isolates a nonzero vector in each summand.

In dimension four, 13 and 5 exclude at most an affine line and a point, by §3.1. This cannot contain the acceptable set, whose affine span is full by symmetry. In dimension five the primes 13, 5, 11 exclude an affine plane, a line and a point respectively. A symmetric spanning set contains five independent opposite pairs. If the plane misses zero, it contains at most one point from each pair, leaving at least five to be covered by four points. If it contains zero, it contains at most two independent pairs, leaving at least six points. Both are impossible.

Together with §§2–3 this proves (1) by induction for the stated class of solvable groups with bounded odd chief dimensions. There are no restrictions on the number of chief factors.

## 5. Quantitative lemmas for solvable groups

We give the details of the order bound separately. We need three facts.

**Small quotient.** If a solvable group \(Q\) has order \(<1728\), every minimal odd-prime intersection equals \(O_p(Q)\), the largest normal \(p\)-subgroup. Indeed induct using (3). For \(p\ne r\) the stabilizer there can be made the kernel on the chief factor. This is automatic in odd characteristic by §3.1. In characteristic two, an abelian image also suffices. A failure would require a nonabelian \(p\)-group of order at least \(p^3\) and dimension at least \(ep\), \(e=\operatorname{ord}_p(2)\ge2\), by the \(m<p\) case of §3.1. Then the order is at least \(3^3 2^6=1728\). When the quotient minimum is the core, its kernel on the chief factor is normal in the quotient. Its preimage is the direct product of the elementary abelian factor and the lifted intersection, since that intersection maps bijectively onto the kernel and centralizes the factor. Its unique Sylow \(p\)-subgroup is normal. For \(p=r\) simply take the full preimage of the quotient core. A normal Sylow intersection is necessarily \(O_p\), since this core is in every Sylow.

**Cost of a nonnormal minimum.** For any solvable \(Q\), a minimal intersection \(J\) of a Sylow 2-subgroup \(S\) with a conjugate satisfies
\[
                   J\ne O_2(Q)\ \Longrightarrow\ [S:J]\ge4. \tag{5}
\]
For a proof assume the index is at most two, and induct through a minimal normal subgroup. In characteristic two use preimages. In odd characteristic write the image of \(J\) as \(C_L(w)\) as in (3). Both \([\bar S:L]\) and \([L:C_L(w)]\) are at most two. By induction \(L\) is the quotient 2-core. The span of the orbit of \(w\) has at most two generators permuted by \(L\), and \(C_L(w)\) fixes that whole span pointwise since it is normal in \(L\). If it acted nontrivially on an invariant complement, adding a suitable vector of the complement to \(w\) would strictly shrink its stabilizer. Thus \(C_L(w)\) is the kernel, and normality follows as in the preceding paragraph. Likewise an abelian Sylow 2-subgroup implies core minima by induction and the abelian regular-vector fact.

If \(J\) fails to commute with \(O_p(Q)\) for an odd \(p\), necessarily \(8p^2\mid |Q|\). The 2-part follows from the abelian case. If \(|O_p(Q)|=p\), taking this normal subgroup in (3) would force \(J\) to centralize it by regularity on a line. The case \(O_p=1\) is immediate.

**A small acting 2-group.** Over \(\mathbb F_3\) or \(\mathbb F_5\), if a 2-group \(D\) of order \(2^a\le16\) acts on any finite vector space, the fraction of vectors satisfying its condition in (4), up to conjugacy in \(D\), is at least \(\theta^a\) where \(\theta=14/25\). The estimate is translation invariant.

Induct on the acting group order, ignoring trivial constituents. On one nontrivial irreducible summand let \(H\) be the image, and \(E\) the endomorphism field of size \(s\). Over \(E\) the degree is one or two. Indeed the square of this degree is bounded by the group order, with a separate trivial constituent of the group algebra, and the degree is a power of two. For the latter familiar fact one may extend to an algebraic closure and use induction along an index-two normal subgroup. A simple submodule for that subgroup and its translate either coincide or sum directly to the whole irreducible module.

In degree one all nonzero vectors work and drop the stabilizer index by a factor at least two, at cost fraction at least \(2/3\). In degree two the image is nonabelian, of order 8 or 16. For \(s=3,5\), take a nonzero target or any nonzero vector for a zero target. The image orbit and its scalar multiples give at least two projective directions by irreducibility. This contributes at least \(2(s-1)/s^2\ge8/25>\theta^2\). Each stabilizer has index at least four, because the center contains the scalar \(-1\) and there are at least two directions.

For \(s\ge9\) there are at most eight involutions with a fixed line in the image. To check this, in the nonsplit plane Sylow of §4.1 all such involutions are outside the cyclic scalar subgroup, so there are at most half the image order. In the split plane Sylow let \(D_0\) be the diagonal subgroup of the image. It has index two by irreducibility. There are at most two diagonal reflections. If any occur, the determinant is nontrivial on \(D_0\), so at most \(|D_0|/2\) off-diagonal elements have determinant \(-1\). Thus the total is at most \(|D_0|\) since \(|D_0|\ge4\). If there are no diagonal reflections, the off-diagonal coset suffices as a bound. Any nontrivial point stabilizer contains an involution. Consequently the regular fraction is at least
\((s-1)(s+1-8)/s^2\ge16/81>\theta^3\),
and the index drops by a factor at least eight.

To combine the estimates, fix each successful first component. If its stabilizer in \(D\) is \(K\) of index at least \(2^b\), the first-component bound above is at least \(\theta^b\) for the given choice of \(b=1,2,3\). Transport the remaining target by the group element used for this first component, then use induction on \(K\) on the complementary module. Further conjugation by \(K\) leaves the first component fixed. The conditional fraction is at least \(\theta^{a-b}\). This proves the claimed bound, also when an action has a kernel.

## 6. All solvable groups of order below 1,080,000

Suppose a smallest solvable counterexample to (1) has order \(<1{,}080{,}000\). Let \(A\) be a minimal normal subgroup of order \(r^d\) and \(h=|Q|=|G/A|\). We need only address a failure of (4). Sections 3–4 leave \(r=3,d\ge6\) or \(r\ge5,d\ge4\), hence \(r^d\ge625\) and \(h<1728\). All odd \(J_p\) are \(O_p(Q)\). If \(J_2\) commutes with every \(J_p\) for odd \(p\ne r\), §3.2 applies. Otherwise §5 gives
\[
       8p^2\mid h\quad\text{for some odd }p\ne r,\qquad
       |J_2|\le 2^{v_2(h)-2}. \tag{6}
\]
In particular \(h\ge72\). These elementary inequalities leave the following ranges. The script `bounds.py` lists all 57 arithmetic possibilities in `bounds.json`.

| \(r\) | \(d\) | Number of possible \(h\) | Bound on \(|J_2|\) |
|---:|---:|---:|:---|
|3|6, 7|12, 3|at most 16|
|5|4, 5|29, 4|at most 16 except \(d=4,h=1152\)|
|7|4|8|at most 4 except \(h=288\)|
|11|4|1|at most 2|

For \(r=3,5\) and \(|J_2|\le16\), the available fraction is at least \(\theta^4=38416/390625\). The odd loss in dimension at most seven over \(\mathbb F_3\) is at most
\[
  1/3^4+1/3^6+1/3^5+2/3^3+1/3^7=202/2187
\]
from \(5,7,11,13,1093\). In dimension at most five over \(\mathbb F_5\) it is at most
\(2/5^2+2/5^5+1/5^4+1/5^3=282/3125\)
from \(3,11,71,13,31\). In both cases \(m<p\) in §3.1 for each odd prime, and the loss is smaller than the available fraction.

For \(r=7\) the possible \(h\)'s are \(72,144,200,216,288,360,400,432\). When \(|J_2|\le4\) it is abelian, so two or fewer nonzero irreducible components suffice to kill its image, giving fraction at least \((6/7)^2\). Here and below an abelian group of order \(p^a\) needs at most \(a\) such components, by choosing them one by one to decrease the kernel. For prime 3 the full Sylow in degree four is free on a fraction \((6/7)^4(3/4)\) by the three-label test of §4.1 and the fourth nonzero coordinate. The only other possible odd loss is \(1/7^4\) from prime 5. Together the losses are at most \(1430/2401<36/49\). For \(h=288\) the 3-part is only 9 so its loss is at most \(2/7\). The 2-group has order at most eight. In the abelian case the available fraction is at least \((6/7)^3\). Otherwise a nonabelian irreducible image, if present, is faithful of order eight and is of degree two over its endomorphism field. The reflection count in §5 with at most four reflections gives regular fraction at least \(6(8-4)/49=24/49\). If all irreducible images are abelian the entire image is abelian. This covers \(288\). For \(r=11,h=72\) the 2-fraction is at least \(10/11\) and only 3 can interfere, with loss at most \(1/121\).

**The remaining case \(r=5,d=4,h=1152=2^7\cdot3^2\).** Noncommutation forces \(T=O_3(Q)\) to have order nine. It is a normal Sylow and \(Q=T\rtimes S\) with \(S\) the given Sylow 2-subgroup. The intersections for \(S\) are exactly \(C_S(t)\), \(t\in T\). A cyclic \(T\) has a generator realizing the kernel, incompatible with noncommutation. Thus \(T=C_3^2\) and \(J_2=C_S(t)\) for some nonzero \(t\). The action of \(J_2\) on \(T\) has order at most two since the stabilizer of a nonzero vector in \(\mathrm{GL}_2(3)\) has order six.

If \(T\) acts trivially on \(A\) there is no 3-condition. If its image has order three, its fixed space is zero by normality and irreducibility of the \(Q\)-module \(A\). Thus the 3-condition forbids one point. The set satisfying the 2-condition spans after centering by the same sign argument as in §4.3, so cannot lie in one point.

In the faithful case \(A\) splits as two inequivalent irreducible 2-dimensional \(T\)-modules, with independent characters over \(\mathbb F_{25}\). Indeed nontrivial characters over this field pair under inversion by Frobenius, and faithfulness needs at least two pairs. Write \(A=\mathbb F_{25}\oplus\mathbb F_{25}\). The kernel in \(J_2\) of the action on \(T\) acts by a diagonal 2-group of scalars, of order at most eight on each component. On pairs of nonzero entries its image acts freely. If there is a second coset, its elements either all interchange the components or all preserve them. Transport between the components is scalar times a field automorphism, since conjugation transports multiplication by a primitive cube root to multiplication by that root or its inverse.

In the interchange case, for each nonzero first entry at most eight second entries allow a fixed pair under some element of that coset. In the preserving case at least one coordinate has nontrivial Frobenius part. On that coordinate a fixed nonzero entry satisfies \(z^{1-5}=c\), where \(c\) ranges in a coset of the scalar subgroup of order eight. The map has image of order six and kernel of order four, so at most \(2\cdot4=8\) entries can be fixed. In either case the 2-image is free on at least \(24\cdot16\) pairs, while the translated 3-condition costs at most \(2\cdot25\) points. This settles the last case.

Consequently (4) can always be met in the proposed minimal counterexample. This contradiction proves the stated solvable order bound.

## 7. Two extension rules and the remaining obstruction

**Nilpotent kernel.** Let \(N\lhd G\) be nilpotent, and suppose that in \(G/N\) for each given diagonal family there is one conjugator giving all \(O_p(G/N)\) simultaneously. Then \(G\) satisfies the conjecture. In fact we get the diagonal version of (1) with exact minimal targets. Take a \(G\)-chief series through \(N\). Each of its factors inside \(N\) is elementary abelian and centralized by \(N\). For example this follows from the nontrivial intersection of a nontrivial normal subgroup of a finite nilpotent group with its center, applied modulo the preceding term, and minimal normality.

Descend the prescribed targets to the top quotient using §2, then lift back successively. All descended targets at the top are necessarily the cores. Keep the chosen top conjugator fixed modulo \(N\). At each subsequent step the current intersections project into those cores, so any two at distinct primes commute modulo the image of \(N\). Their actions on the next factor therefore commute. Apply §3.2 to realize the exact next minimal targets via (2)–(3). This proves the rule for arbitrary finite \(G\). It covers nilpotent-by-nilpotent groups as well as nilpotent kernels under simple quotients, by the results cited in §1.

**Trivial intersections on top.** Suppose \(N\lhd G\), the translated minimality conclusion with arbitrary left and right Sylows holds in \(N\), and the quotient admits simultaneous trivial intersections, also for arbitrary left and right families. Lift the quotient witness to \(b\in G\). Every \(I_p(ab)\), \(a\in N\), lies in \(N\), so the problem on this coset is precisely the translated problem for \(P_p\cap N\) and \({}^bR_p\cap N\), both Sylows of \(N\). A smaller global intersection would also lie in \(N\) and would occur in this same restricted family by Sylow conjugacy in \(N\). This proves the translated conclusion for \(G\). This statement is verified in `Partial.lean`. One must check the translated hypothesis on the quotient, since ordinary diagonal synchronization alone need not supply it by this argument.

**What still fails in the induction.** For a solvable group, on an odd chief factor the odd \(J_p\)'s commute with one another, but \(J_2\) may fail to commute with some of them. In fact the group generated by any set of these minimal intersections for primes \(\pi\) has no prime divisors outside \(\pi\). For odd \(\pi\) this follows from §3.3. Otherwise induct on order and project through a minimal normal subgroup \(A\). The projections are contained in minimal quotient intersections by (3), so generate a \(\pi\)-group. If \(r=\operatorname{char} A\) is outside \(\pi\), it is odd. In the preimage of the generated quotient group choose a complement to \(A\), conjugated to contain \(J_2\) using Sylow theory. Every odd \(J_p\) centralizes \(A\) by §3.1 and (3). An element of \(p\)-power order centralizing \(A\) has zero \(A\)-component relative to this complement, since the two components commute and their orders are coprime. Thus all the intersections lie in the complement. If \(r\in\pi\) the induction is immediate.

This reduces the missing solvable step to (4) for a **coprime solvable linear group** generated by a 2-group and commuting odd prime-power groups, with the extra restrictions imposed by their origin as minimal intersections. For odd \(p\) it suffices to make \(a+t_p\) regular for the image, by §3.1. The 2-condition is a prescribed stabilizer up to conjugacy. Section 11 uses the action of the entire quotient on the chief factor to put further restrictions on the joint action. The general nonsolvable case also requires handling nonabelian minimal normal subgroups when the quotient hypothesis of the gluing rule fails.

**A false stronger linear lemma.** In \(\mathbb F_{49}=\mathbb F_7[i]\), \(i^2=-1\), let \(D\) be generated by multiplication by \(2+2i\) and Frobenius. It is dihedral of order 16. Every nonzero vector is fixed by exactly one reflection, since the norm-one scalars of order dividing eight are all present. To have stabilizer contained in \(D_1\) one must take a nonzero vector in \(\mathbb F_7\). But \(\operatorname{diag}(1,2)\) in the basis \(1,i\) generates a group of order three fixing precisely that line, so a trivial 3-stabilizer is impossible there. Allowing conjugacy of \(D_1\) gives 18 solutions. The generated group has order 2016, divisible by seven. Thus this example refutes only the unrestricted *exact-target* linear approach. It is not a witness against (4) or against the conjecture. See `obstruction.py`.

## 8. Computation and examples

### 8.1. The catalog through order 1,000

For coprime Sylow counts, the conjugation action on the product of the Sylow sets is transitive. The orbit of a tuple has size divisible by each coordinate orbit size, since its stabilizer lies in each coordinate stabilizer. Pairwise coprimality forces the product to divide this size, proving transitivity. With at most two prime divisors, the Sylow counts are pairwise coprime by Sylow's theorems. This part is checked in Lean.

For a product of three distinct primes each nonnormal Sylow has prime order, and the only bad conjugators normalize it. The sum of the bad fractions is at most \(1/3+1/4+1/6<1\), since the number of Sylows is at least \(p+1\) when greater than one. This covers the only other orders omitted by the search.

The input is [GAP SmallGrp, layer 2](https://github.com/gap-packages/smallgrp/tree/a62d4682299ac3592b70ed45ae52e639a78694e6/small2), pinned to the commit in `catalog.py`, with hashes in `small2/SHA256SUMS`. The code reads raw catalog positions. It does not call a system GAP installation. See [GAP's code format](https://github.com/gap-system/gap/blob/master/lib/randiso.gi) for the pc encoding. File selection follows [smlgp2.g](https://github.com/gap-packages/smallgrp/blob/a62d4682299ac3592b70ed45ae52e639a78694e6/small2/smlgp2.g). The completeness of the external group library is assumed.

The single-worker `explore.py` and `engine.c` do the following.

1. For each selected order, read **all** entries. For permutation entries enumerate distinct permutations by breadth-first multiplication. For pc codes decode relative orders, powers and commutators. Extend the tail group one cyclic step at a time. With \(\alpha(z)=g^{-1}zg\), relative order \(l\), \(c=g^l\), multiply normal words by
\[
 (g^a z)(g^b w)=g^{(a+b)\bmod l}\,c^{\lfloor(a+b)/l\rfloor}\alpha^b(z)w.
\]
The engine checks that \(\alpha\) is bijective, respects multiplication along every tail-generator edge, fixes \(c\) and satisfies \(c\alpha^l(z)=zc\). These give the cyclic extension relations, including the case of a nonsplit extension.
2. Build one Sylow at each prime by adjoining normalizing \(p\)-elements until the full \(p\)-part is reached. The normalizer condition in a finite \(p\)-group guarantees a next element inside some Sylow whenever needed. Check closure and size. For each \(g\), record a bit for each \(s\in P\) for which \(g^{-1}sg\in P\). Keep a mask just when no occurring proper subset is present. For the first entry of every order and every permutation entry the Python code also checks the masks by direct set intersection.
3. For \(P'={}^tP\), use \(I(P',g)={}^t I(P,t^{-1}gt)\). Enumerate \(t\) modulo \(N_G(P)\). Conjugate one coordinate with the largest number of Sylows to the standard one, and exhaust **every** choice for the others. Intersect their masks of good conjugators. The extra prescribed-target test keeps all choices of individual minimal subgroups, including in the fixed coordinate. No sampling or independence assumption enters this catalog test.

| Quantity | Result |
|---|---:|
| Selected orders / groups | 163 / 21,245 |
| pc entries / permutation entries | 21,037 / 208 |
| Groups with at least three nonnormal Sylows | 213 |
| Groups lacking a core intersection at some prime | 18 |
| Ordinary family scans / represented families | 88,483 / 3,910,884 |
| Prescribed scans / represented target families | 94,402 / 4,076,091 |
| Failures of either test | 0 |

The minimum ordinary fraction is \(1/4\) at catalog position \((720,767)\). The 2,700 families give 180, 192, 196 or 208 successes, with respective frequencies 720, 900, 720 and 360. The minimum prescribed fraction is \(20/336\) at \((336,208)\). In the ordinary test a union bound also worked in every enumerated group. The 18 groups without core intersections occur at orders \(336,360,504,672,720,792,936\). Per-entry counts are in `catalog_results.jsonl`.

The separate audit in `audit.py` verifies all 41 input hashes and count identities, then checks all families without orbit reduction for these 18 groups and the worst ordinary example. It reconstructs both extremal groups directly from permutations using SymPy. For the other 17 it reuses the constructed group laws, checks associativity on all right-generator edges, and uses a different subgroup search and direct set intersections. The histograms are in `audit.log`.

### 8.2. Strict distinction between the two minima

Let \(T_m\) be the full automorphism group on the leaves of a rooted complete binary tree with \(m\) leaves, \(m\) a power of two. It has order \(2^{m-1}\). Write \(W_m=C_2^m\rtimes T_m\) for the signed permutation group. For \(H=\mathbb F_3^4\rtimes W_4\) of order 10,368, the intersections of \(W_4\) with its conjugates are the point stabilizers on \(\mathbb F_3^4\). The routine `quotient_spectrum` in `wreath.py` enumerates all \(128\cdot81\) action pairs. Among distinct minimal stabilizers it finds **eight of order 4 and sixteen of order 8**, with 32 input vectors realizing each order. Their common core is trivial. This is an example where handling only the smallest order discards valid choices.

### 8.3. A family with very sparse simultaneous witnesses

Let \(B_m=\mathbb F_{25}^m\rtimes(C_3^m\rtimes W_m)\). The \(C_3\)'s multiply by a fixed cube root of unity \(\omega\ne1\) in the corresponding coordinate, the signs apply \(z\mapsto z^5\) and invert the corresponding \(C_3\), and \(T_m\) permutes coordinates. Form \(G_m=B_m^5\rtimes C_5\) with the cyclic block shift. All three primes are active. Its order is \(5(75^m2^{2m-1})^5\). Put \(n=5m\), \(N=\mathbb F_{25}^n\) and \(E=C_3^n\).

By simultaneous conjugation take the chosen Sylow 2-subgroup to be \(W_m^5\). A Sylow 3-subgroup is the translate of \(E\) by a center \(t\in N\), since \(E\) is normalized by the signed permutations and the shift. A Sylow 5-subgroup is the preimage modulo \(N\) of a conjugate of the shift. Write elements as \((v,a,d)\) with \(v\in N,\ a\in E,\ d\in W_m^5\rtimes C_5\).

* The 2-intersection is the stabilizer in \(W_m^5\) of \((a,v)\), since \(d\) normalizes the chosen Sylow 2-subgroup. The sign involution on a single letter is \((a_i,v_i)\mapsto(-a_i,v_i^5)\), with \(a_i\) written additively modulo three. Of 75 letters, five are fixed and 70 are free. Hence there are \(b_1=35\) free orbits. Combining two free and inequivalent children gives \(b_{2m}=\binom{b_m}{2}\). Thus the exact fraction with trivial 2-intersection is \((b_m|W_m|/75^m)^5\).
* The 3-intersection is trivial precisely when each \(v_i\) avoids one value, the corresponding coordinate of \(t-a\cdot(dt)\), where the dot denotes the scalar action. Indeed the two Sylows act as coordinate rotations about centers \(t\) and \(v+a\cdot(dt)\). Its success fraction is \((24/25)^n\).
* For 5 we must avoid the normalizer of the chosen order-five subgroup modulo \(N\). For the untwisted shift its normalizer there consists of the diagonal base group and the shift. Thus the success fraction is \(1-(3^m|W_m|)^{-4}\), and the minimum is \(N\).

For any given family and fixed \(d\), choose \(a_i\in\{1,-1\}\). At most \(2^m\) of the \(2^n\) choices fail for 5. In fact the bad choices in \(E\), if nonempty, are a coset of the centralizer in \(E\) of a conjugate shift. This is a signed permutation of the diagonal \(C_3^m\), with any one block determining the others. For the 2-condition signs now uniquely normalize each \(a_i\) to 1, applying Frobenius to \(v_i\) when needed. Each normalized scalar has a list of 24 choices after the 3-condition. In each block choose a \(T_m\)-free list coloring. For a quantitative proof let \(l_1=24\), \(l_{2m}=l_m(l_m-|T_m|)\). There are at least \(l_m\) free assignments per block even for different lists, since after choosing the first child at most \(|T_m|\) assignments in the other child share its orbit. Positivity follows also from \(l_{2m}/|T_{2m}|=\binom{l_m/|T_m|}{2}\). This proves a uniform lower bound on the simultaneous success fraction of
\[
        \frac{2^{5m}-2^m}{3^{5m}}\left(\frac{l_m}{25^m}\right)^5 .
\]
It is positive even when a random search is impractical. For \(m=4\) the separate 2- and 3-success fractions already sum to less than one, so the usual union bound fails. For \(m=128\) the 2-success fraction alone is about \(4.76\cdot10^{-24}\). The script computes the exact recurrences for \(m=1,2,\ldots,128\) through powers of two, and checks 32 explicit constructed lifts at each size with \(d=1\), using randomized centers and conjugate shifts. These 256 sample tests are distinct from the proof for every family.

## 9. Computer-assisted extension to a larger solvable range

The following improves the dimension and order bounds in §§4–6. It uses two exhaustive computations on small linear groups. The earlier arguments can be read without relying on these computations.

### 9.1. Four-dimensional 2-groups

For \(D\le\mathrm{GL}(V)\) a 2-group and target \(u\), let
\[
        B_D(u)=\{v\in V:\ \exists h\in D,\ D_v\le h D_u h^{-1}\}.
\]
Here \(D_v\) is the vector stabilizer. The minimum of \(|B_D(u)|\) occurs at some inclusion-minimal vector stabilizer, by containment. For such a stabilizer it is the sum of the frequencies of all stabilizers in its \(D\)-conjugacy class.

Over each of \(\mathbb F_3\) and \(\mathbb F_5\), take a plane Sylow 2-group as in §4.1, and take its wreath product with the swap of two planes. This is a Sylow 2-group in dimension four by comparing orders. Every \(D\) can be put inside it by a basis change.

| Field | Sylow order | Subgroups | Classes under this Sylow | Minimum over \(D,u\) |
|---|---:|---:|---:|---:|
| \(\mathbb F_3\) | 512 | 1,718 | 298 | 16 |
| \(\mathbb F_5\) | 2,048 | 16,952 | 2,579 | 64 |

The computation is `rank4.py`. For reproducibility its principal completeness checks are as follows.

1. Construct the monomial or semilinear actions, the multiplication table \(M\) and the action table. In characteristic three the field is \(\mathbb F_3[i]\) with \(i^2=-1\) and generator \(1+i\) of the multiplicative group. Check the action against multiplication by every chosen generator on every element.
2. Descend from the Sylow. Every maximal subgroup of a finite 2-group is the kernel of a nonzero homomorphism to \(C_2\). For a generating list record the parity vector of one word for each element. Enumerate the assignments of zeros and ones to generators. The assignment defines a homomorphism precisely if the word values change by the assigned generator value at every right-generator edge. This checks all relations because one can traverse a word one letter at a time. Retain every nonzero kernel, marking its whole conjugacy orbit under the ambient Sylow generators. Descending from one representative suffices since conjugation transports the maximal subgroups as well. All subgroups occur by finite descent.
3. For each subgroup restrict the precomputed stabilizer masks of **all** vectors. Take the inclusion-minimal masks. For a mask realized at \(v\), applying a subgroup generator to \(v\) gives the conjugate mask. Traverse these orbits and sum their frequencies. Here conjugacy is under the tested subgroup itself, not under the ambient Sylow. The raw counts by subgroup order, class counts, minima and minimizing examples are in `rank4_F3.json` and `rank4_F5.json`.

We use a product observation repeatedly. For an invariant direct sum \(X\oplus Y\), first take a successful \(X\)-component, transporting the target by a witnessing element of \(D\). Then impose the condition on \(Y\) for the stabilizer of the chosen \(X\)-component. Conjugations in that stabilizer preserve the first condition. Thus successful second components can be chosen separately in each fiber. This is the same argument as in §5.

### 9.2. Additional chief dimensions

In characteristic five and dimension four, a 3-Sylow has two scalar blocks over \(\mathbb F_{25}\). Its nonfree points are contained in two planes. The other odd losses are an affine line for 31 and a point for 13. The arbitrary translates therefore cost at most \(2\cdot25+5+1=56<64\) points, or 55 using the common point of the two planes.

In dimension five the 2-Sylow can be taken inside the direct product for a four-space and a line, by comparing orders. Use a nonzero line coordinate relative to the 2-center. On each of the four slices there are at least 64 available points by applying the computation to the kernel of the action on the line. The two 3-exclusions are affine 3-flats, and the 31-exclusion is an affine plane. For each of these three flats whose projection to the line is constant, avoid that slice. At least one of the four slices remains. On it the three flats together cost at most \(25+25+5\). The 13-exclusion is a line, and 11 and 71 each cost a point. The total is at most \(62<64\).

In characteristic three and dimension six take the block sizes \(4+2\), again containing a full Sylow 2-subgroup. First select 16 admissible four-space components. In every fiber select four admissible plane components given by two distinct punctured directions, using the half-direction result of §4.1. These four points meet an affine line in at most two points, since they are \(\{\pm u,\pm v\}\) for independent \(u,v\). The whole selection may be translated to account for \(t_2\). For an affine \(k\)-flat whose projection to the first block has dimension \(j\), at most \(\min(16,3^j)2^{k-j}\) selected points can lie on it. Taking the maximum over \(0\le j\le4,\ 0\le k-j\le2\), the bounds for \(k=0,1,2,3,4\) are \(1,3,9,18,36\). In dimension seven take two nonzero slices in a new line coordinate and repeat the construction in each. A \(k\)-flat lies in a slice or hits the two selected slices in flats of dimension \(k-1\). The same five bounds hold.

In dimension six the losses from 13, 5, 11 and 7 are bounded by \(2\cdot18+9+3+1=49<64\). In dimension seven the 13-flats have dimension four, the 5-flat dimension three, the 11-flat dimension two, the 7-flat dimension one and 1093 costs a point. The bound is \(2\cdot36+18+9+3+1=103<128\). The lists of flats follow from §3.1 since \(m<p\) for every relevant odd prime. This proves (4) in all four additional cases, using the computed table.

**Extended chief-factor criterion.** A solvable group satisfies (1) if there is a chief series with unrestricted 2-factors, dimensions at most seven over \(\mathbb F_3\), at most five over \(\mathbb F_5\), and at most three over all larger prime fields.

### 9.3. Extended order bound

Now suppose a smallest solvable counterexample to (1) has order less than
\[
                     1728\cdot7^4=4{,}148{,}928 .
\]
The smallest remaining factor size is \(7^4\), so §5 and (6) still apply. The enumeration of **integers** in `extended_bounds.py` produces 51 triples \((r,d,h)\). There are four for \((3,8)\), one for \((3,9)\), three for \((5,6)\), 33 for \((7,4)\), four for \((7,5)\), four for \((11,4)\) and two for \((13,4)\). There cannot be a larger prime since \(72\cdot17^4>4{,}148{,}928\).

If \(2^{v_2(h)-2}\le4\), use the abelian lower bound \((1-1/r)^2\). For each odd \(p\ne r\) dividing \(h\) and \(|\mathrm{GL}_d(r)|\), the loss for the enclosing Sylow is
\[
  1-(1-r^{-e})^m
  \begin{cases}
    1 & m<p,\\
    1-k^{1-p} & p\le m<2p
  \end{cases}
\]
with the notation of §3.1. The factor on the right multiplies the success probability \((1-r^{-e})^m\) before subtraction from one. There is at most one \(p\)-cycle in this range. The script checks these hypotheses and sums the losses as rational numbers.

The remaining cases all have \(r=7,d=4\).

* For \(h=288,800,864,1440\) the 2-group has order at most eight and gives fraction at least \(24/49\) as in §6. The 3-group has order at most 27. For an abelian image its loss is at most \(3/7\). A nonabelian image must have order 27 and embed faithfully in the first triple of the Sylow \((C_3\wr C_3)\times C_3\), since a proper image on that triple would be abelian and the last factor is abelian. Its permutation part is transitive and its diagonal subgroup has order nine. That diagonal subgroup cannot contain a nonidentity scalar supported on one coordinate, since conjugation would then give all three coordinate groups. Every triple with exactly two nonzero entries is therefore free, as are all full-support triples with nonconstant cube labels. This gives \(108+162=270\) free triples out of 343, for loss at most \(73/343<3/7\). A possible 5-condition costs \(1/2401\).
* For \(h=576,1600\), the 2-group has order at most 16. If its image is abelian use \((6/7)^4\). Otherwise take an irreducible constituent with nonabelian image. As in §5 this has degree two over its endomorphism field. If the field is larger than seven, it has size at least 49 and the eight-reflection estimate gives free fraction at least \(24/49\) and index drop at least eight. Over seven itself the plane argument of §4.1 supplies at least four directions. For image order 16 every nonzero point stabilizer has order at most two, since the stabilizer in \(\mathrm{GL}_2(7)\) has order 42. For order eight use the regular vectors counted in §6. In either case the index drops by at least eight, leaving order at most two on the other components. The combined guarantee is at least \((24/49)(6/7)\). The 3-loss is at most \(2/7\), and a possible 5-loss is \(1/2401\).
* For \(h=1152\) use the normal subgroup \(T=C_3^2\) as in §6. The cases of an image of order at most three are unchanged. In the faithful case the image of \(S\) on \(T\) is nonabelian, since an abelian image has a regular vector and \(J_2\) would centralize \(T\). It is irreducible on \(T\), since otherwise it splits into characters. A central involution acts as \(-1\), so each orbit on nonzero characters of \(T\) has at least four elements. Over \(\mathbb F_7\) these characters split, and the four-dimensional faithful module must have four different nontrivial weight lines, each of multiplicity one. The kernel of the \(J_2\)-action on \(T\) acts by signs on the lines. Its possible second coset moves some pair of coordinates, and fixing a full-support vector would require one coordinate to be a fixed multiple of the other up to sign. Excluding those two values leaves fraction at least \(6^3\cdot4/7^4>2/7\), sufficient for the 3-condition.

The smallest certified difference between the lower bound and the total loss in the 51 rows of `extended_bounds.json` is \(146/2401\). This proves the larger **computer-assisted solvable bound**, subject to the two subgroup enumerations. No assertion of a general order cutoff is made for nonsolvable groups.

## 10. Verification and reproducibility

**Lean scope.** `Partial.lean` is a separate file importing `FormalConjecturesUtil`. It does not import the problem theorem. The checked declarations include diagonal transitivity for actions of coprime degrees, prescription for pairwise coprime Sylow counts, the corresponding synchronization conclusion, and its specialization to at most two prime divisors. They also include the coprime commutator lift, restriction of Sylows to a normal subgroup, the gluing theorem of §7 for a quotient with simultaneous trivial intersections, and the implication from translated to diagonal minimality. Each of the seven `#print axioms` checks on the principal results reports exactly `[propext, Classical.choice, Quot.sound]`. See `lean.log`. The general theorem, the odd-prime argument and the large solvable bounds are **not** formalized. I did not create a `solution.lean` claiming a resolution.

**Computational scope.** The independent count in `rank4.py` restricts the action table to each tested subgroup, recomputes point stabilizers and checks all conjugates of representative stabilizers. It also checks the maximal-subgroup count using the quotient by the subgroup generated by squares. That quotient is elementary abelian, and the number of maximal subgroups is its order minus one. The code checks both fields separately. The intermediate bound in §9 uses the finite table in §9.1. The bounds in §§6 and 11–13 can be checked by hand. The Python calculations in `structural_bounds.py`, `six_bounds.py` and `final_bounds.py` check the parameter ranges and rational inequalities in §§11–13. They rely on the structural group arguments there. Only §8.1 is a search through a catalog of finite groups.

To reproduce on this setup, start PowerShell in the attempt directory and run

```powershell
.\reproduce.ps1
```

The script sets two-thread limits, puts temporary data in the attempt directory, builds `engine.dll` from `engine.c` with the Lean toolchain's Clang, runs the Python checks sequentially, and runs `lake env lean -j2` from the reference checkout with the absolute path of `Partial.lean`. No Lean test file is copied to the checkout. The Python dependencies are NumPy, SymPy and PyTorch with CUDA for the optional geometry check. Use `.\reproduce.ps1 -SkipCuda` to omit that cross-check. The CUDA calculation uses int8 inputs and int32 sums. Its observed peak reserved tensor memory was 44,040,192 bytes. No floating-point threshold decides a mathematical case.

Individual commands, after building the engine, are

```powershell
python catalog.py
python -u explore.py
python -u audit.py
python obstruction.py
python wreath.py
python bounds.py
python rank4.py 3
python rank4.py 5
python extended_bounds.py
python structural_bounds.py
python six_bounds.py
python final_bounds.py
python rank3_gpu.py
```

The original raw SmallGrp files are cached in `small2/`. The catalog script fetches missing files from the pinned revision. The main logs are `reproduce.log`, `search.log`, `audit.log` and `lean.log`. All search conclusions are confined to their stated domains. In particular nothing in the successful finite checks gives a compactness or induction argument covering the remaining groups.

## 11. Using irreducibility of the chief factor

The preceding linear estimates allowed arbitrary actions in (4). Here we use their origin as Sylow intersections. This gives stronger bounds by a paper argument, independent of the catalog, the four-dimensional subgroup enumerations and the GPU calculation.

**Theorem.** For a finite solvable group, (1) holds if it has a chief series in which each odd chief factor of order \(r^d\) satisfies at least one of
\[
                d\le5,\qquad d\text{ is prime},\qquad r=3\ \text{and}\ d\le11 .
\]
There is no restriction on 2-chief factors. Also (1) holds for all finite solvable groups of order **strictly less than 27,000,000**.

### 11.1. Passing to the faithful irreducible action

At an odd minimal normal factor \(V=\mathbb F_r^d\) put \(R=\operatorname{im}(Q\to\mathrm{GL}(V))\) in the notation of §2. It is solvable, faithful and irreducible on \(V\). Write \(D_p\) for the image of \(J_p\) in \(R\). It is enough to solve (4) for \(D_p\) with \(p\ne r\). Each \(D_p\) is contained in **some minimal Sylow intersection** \(M_p\) in \(R\). Indeed apply (3) repeatedly down a chief series of \(Q\) through the kernel of this action, choosing a new containing minimal intersection at each step. When the layer has characteristic \(p\), use the full-preimage case instead. This containment is the only conclusion needed about projection.

Call the minima for \(p\) in a group *core minima* if they all equal \(O_p\). If all relevant minima in \(R\) are core minima, the \(D_p\) commute across primes and §3.2 applies. We record a few useful facts.

1. For an abelian normal subgroup \(B\) of order prime to \(p\), (2)–(3) for \(p\) work without change, with \(B\) written additively. The two complements are conjugate by Schur–Zassenhaus, conjugation on \(B\) factors through the quotient, and every translation is available. When the quotient has core minima and the effective action of its \(p\)-core on \(B\) has a regular orbit, core minima lift by the normal direct product argument of §5. They also lift through a normal \(p\)-subgroup by full preimages. In particular they lift through any central subgroup, by separating its \(p\)-part.
2. A solvable group with abelian Sylow \(p\)-subgroups has core minima for \(p\) by the induction of §5. Also a solvable group all of whose odd Sylows are cyclic has core minima at **every** prime. Indeed its odd chief factors have prime order, so on each such factor the action of a 2-group has cyclic image and a regular orbit for that image. Induct for prime 2 through these layers and the 2-layers.
3. If \(B\) is abelian normal and \(R/B\) has cyclic Sylows at all primes, then \(R\) has core minima at all primes. For fixed \(p\), first lift from \(R/B\) through \(B_p\) to \(R/B_{p'}\). The resulting normal \(p\)-core acts on \(B_{p'}\) through a cyclic group since \(B\) is abelian. A faithful nontrivial cyclic \(p\)-group acting on any group has a regular orbit, by taking an element moved by its unique subgroup of order \(p\). Now use fact 1.

We will also use the following consequence when a normal abelian \(p\)-subgroup \(T\) of \(R\), \(p\) odd, does **not** commute with \(D_2\). Apply (3) to \(M_2\) modulo \(T\), with \(L\) the containing minimal quotient intersection and \(H\) its effective image on \(T\). Then the image of \(M_2\) acting on \(T\) is an inclusion-minimal point stabilizer \(K\) in \(H\). It is nontrivial, since it contains the action of \(D_2\). Consequently \(H\) has no regular orbit on \(T\), and
\[
                           [H:K]\ge4. \tag{7}
\]
Indeed if \(K\) has index at most two it is normal. The averaging idempotent for \(K\) splits \(T=C_T(K)\oplus W\) into \(H\)-invariant summands, using the inverse of \(|K|\) modulo the exponent of \(T\). The point with stabilizer \(K\) belongs to the first summand. Adding a vector of \(W\) moved by \(K\) strictly decreases its stabilizer. Such a vector exists by faithfulness, proving (7). Also \(H\) acts faithfully on \(T/pT\). Any subgroup acting trivially there fixes a lift of every class by averaging. Its fixed subgroup \(C\) then has \(C+pT=T\), whence \(C=T\) by iteration. A regular vector in \(T/pT\) would have a regular lift. In particular \(H\) must be nonabelian by §3.1.

Here are two elementary representation facts we need. First \(O_r(R)=1\), since the fixed space of a normal \(r\)-group is nonzero and invariant. For an abelian normal \(B\) of \(R\), consider the distinct characters of \(B\) occurring over an algebraic closure, called its weights. The actions of \(R\) and field Frobenius \(\sigma\) on them commute and together are transitive. Indeed a union of orbits gives a stable sum of weight spaces defined over the original field, since a Frobenius-stable subspace descends by uniqueness of its reduced row echelon form. The number \(t\) of weights therefore divides \(d\), with common multiplicity \(d/t\), and \(t=1\) means that \(B\) is scalar. A nontrivial \(B\) has no trivial weight. The identical argument for isotypic summands of a normal \(p\)-group, \(p\ne r\), shows that its absolute irreducible constituent degrees are equal and divide \(d\). They are powers of \(p\), by the usual index-\(p\) restriction argument. In detail, for a normal subgroup of index \(p\), the translates of a simple submodule span the representation. If the isotypic types are distinct the \(p\) translates sum directly. In the invariant-type case an intertwiner for a coset generator can be rescaled over the algebraic closure to have the prescribed \(p\)-th power by Schur's lemma. This extends the type to the group, and the residual multiplicity space is simple for a cyclic group, hence one-dimensional. Thus if \(p\nmid d\), a normal \(p\)-subgroup is abelian.

Second, if \(T\simeq C_p^2\) and \(H\) as in (7) exists, then \(4\mid d\). In fact a nonabelian 2-subgroup of \(\mathrm{GL}_2(p)\) is absolutely irreducible, since a split sum of lines over the algebraic closure would make it abelian. A central involution acts by \(-1\). On the nonzero characters of \(T\) each orbit has at least two directions, by irreducibility on the dual, and contains both signs. Each orbit size is therefore a multiple of four. These orbits are on the weights of \(T\) because \(H\) comes from the action of a subgroup of \(R/T\). Counting them with multiplicity proves the claim.

### 11.2. Prime dimensions

Let \(d=\ell\) be prime. If some abelian normal subgroup has more than one weight, there are \(\ell\) weight lines and their pointwise permutation kernel in \(R\) is abelian, being diagonal. The permutation group generated by \(R\) and Frobenius on the lines is solvable and transitive. A faithful solvable transitive group of prime degree is affine. Indeed a nontrivial minimal normal subgroup is elementary abelian and transitive, since its orbits have equal size and the action is faithful. An abelian transitive subgroup acts regularly, so this subgroup has order \(\ell\), and its permutation normalizer is the affine group of the prime field. All Sylows of that affine group are cyclic, since the translations have prime order and the multiplier group is cyclic of coprime order. Fact 3 of §11.1 applies.

We give the needed alternative for **both prime dimension and dimension four**. Suppose every abelian normal subgroup of \(R\) is scalar. Put \(F=F(R)\), the product of the normal prime cores, and \(Z=Z(R)\), which is scalar. Then \(C_R(F)\le F\). Otherwise take the inverse image of a minimal nontrivial \(R\)-normal subgroup in \(C_R(F)/Z(F)\). It is a normal nilpotent subgroup since the section is abelian and \(Z(F)\) is central in the centralizer, contradicting \(C_R(F)\cap F=Z(F)\).

Any nonabelian \(P=O_b(R)\) has class two. In class \(c\ge3\) the term \(\gamma_{c-1}(P)\) is characteristic, abelian and noncentral, impossible here. The center \(Z(P)\) is cyclic scalar and \(B=P/Z(P)\) has a nondegenerate alternating commutator pairing into \(Z(P)\). For any absolute irreducible constituent on restriction to \(P\), with degree \(e\),
\[
                                |B|=e^2 .
\]
Indeed its center acts by the same faithful scalars as on \(V\). Matrices for coset representatives in \(B\) are simultaneous eigenvectors for conjugation by \(P\), with distinct characters by the pairing. Thus they are independent. They span the image of the group algebra, the full matrix algebra by absolute irreducibility and semisimplicity. Hence \(e>1\) is a power of \(b\) dividing \(d\). There is at most one such \(P\) in the two dimension cases at hand, and \(F=PZ\). In its absence \(R=F=Z\).

The conjugation action embeds \(R/F\) into the isometries of \(B\). For if \(g\) acts trivially on \(B\), its central commutators give a homomorphism \(B\to Z(P)\). All such homomorphisms arise from the pairing, which is injective into this character group of size at most \(|B|\) since \(Z(P)\) is cyclic. Cancelling an inner automorphism of \(P\) makes \(g\) centralize \(PZ\), which proves the kernel assertion.

Back in prime dimension we must have \(b=e=\ell\) and \(B=C_\ell^2\), since a cyclic group cannot carry this nondegenerate pairing. Thus \(R/F\le\mathrm{SL}_2(\ell)\) on \(B\). All its odd Sylows are cyclic. For the defining prime use the order formula, and for other odd primes use the split torus of order \(\ell-1\) and the norm-one torus of order \(\ell+1\), whose orders have no common odd factor. By fact 2 of §11.1 the solvable group \(R/F\) has core minima. Lift through \(F/Z\simeq B\). For \(p=\ell\) use full preimages. For \(p\ne\ell\) every nonidentity element of \(p\)-power order in \(\mathrm{SL}_2(\ell)\) fixes no nonzero vector of \(B\), since a nonidentity determinant-one matrix fixing a vector is unipotent of order \(\ell\). Fact 1 now gives core minima in \(R/Z\) and then in \(R\). This proves the lifting assertion for prime \(d\).

### 11.3. Dimension four

We first show that \(R\) has core minima for every odd \(p\ne r\).

* If an abelian normal subgroup has two weights, the odd \(p\)-subgroups preserve both two-dimensional spaces over a splitting field. They embed in a product of two plane groups over a finite extension. Their images are abelian by §3.1 since \(2<p\).
* If there are four weights, the line permutation kernel is abelian diagonal and the quotient has order dividing 24. The 2-primary part of the kernel has rank at most four. A chief series through it thus has 2-chief dimensions at most four, since its elementary abelian sections have rank at most four and the quotient permutation group has 2-part at most eight. The odd part of the diagonal kernel contributes no 2-section. Induction as in §5 gives core minima for each odd prime, since the first possible regular-orbit obstruction needs a 2-layer of dimension at least six.
* In the scalar alternative of §11.2 the only nonabelian \(P\) possible has \(b=2,\ |B|=4\) or 16. For exponent two the isometry group is symplectic of order 6 or 720, by counting symplectic bases (in dimension four the count is \(15\cdot8\cdot3\cdot2\)). Otherwise take \(x\) of maximal order \(m\ge4\). Its character under the pairing has order \(m\), so we can choose \(y\) with \([x,y]\) of order \(m\), using representatives in \(P\). Pairing a relation with \(x,y\) gives two independent cyclic factors of order \(m\). Hence \(m=4\) and \(B=C_4^2\). Its automorphism group has order \(16\cdot6=96\) by reduction modulo two. In all cases \(|R/F|_2\le32\), \(|F/Z|\le16\) and \(Z\) is cyclic. A chief series through \(Z,F\) has 2-chief dimensions at most five. The same induction applies. The scalar group itself presents no difficulty.

Thus \(D_p\le T_p=O_p(R)\) at the relevant odd primes, and the \(T_p\) are abelian since \(p\nmid4\). If \(D_2\) centralizes them all we are done by §3.2. Otherwise take \(T=T_p\) not centralized. The automorphisms of \(T\) induced by \(R\) act faithfully on the at most four distinct weights, since the weights separate elements of \(T\). The nonabelian \(H\) from (7) is therefore a Sylow 2-subgroup of \(S_4\), dihedral of order eight, and all four weight lines occur.

If \(p\ge5\), a faithful representation of this dihedral group on \(T/pT\) has a regular vector. Indeed its central involution acts nontrivially on some irreducible summand. That summand is faithful since each nontrivial normal subgroup contains the central involution. The center acts by \(-1\) there, and the only other involutions are four reflections. The union of their proper fixed spaces has size at most \(4/p\) of the summand, and every nontrivial stabilizer contains an involution. This contradicts §11.1. We conclude \(p=3\). By (7) the image of \(D_2\) on \(T\) has order two.

We give the final coordinate argument in a form used again below. Suppose a nontrivial abelian normal \(T=T_p\) has \(d\) distinct weight lines. Their Frobenius orbits have common length \(f\), by transitivity and commutation of the permutations. Each orbit gives a coordinate over \(\mathbb F_s\), \(s=r^f\), on which \(T\) acts by its character scalars. Indeed the field generated by those scalars has degree \(f\), and the orbit sum descends to a one-dimensional space over that field. The centralizer of \(T\) in \(\mathrm{GL}(V)\) acts by separate field scalars. The normalizer permutes the coordinates, with maps \(z\mapsto c z^{r^j}\) on them, since it transports the scalar fields generated by \(T\). In the current case \(f\mid4\) and \(f\) is the order of \(r\) modulo a power of 3, so \(f=1\) or \(2\). In the latter case \(r\equiv-1\bmod3\).

All the odd \(D_q\) at issue centralize \(T\) and are scalar on each coordinate. Let \(D_0=C_{D_2}(T)\). Its coordinate scalars lie in \(\mu=(\mathbb F_s^*)_2\), the subgroup of 2-power order. For each coordinate of \(a\), prohibit zero for that coordinate of every \(a+t_q\) with \(D_q\ne1\), including \(q=2\). At most \(\omega(s-1)\) values are prohibited, where \(\omega\) counts distinct primes, since all the active odd primes divide \(s-1\), and \(s\) is odd. On this product of allowed sets, all odd images act freely at their respective translates and \(D_0\) acts freely at \(a+t_2\).

For each remaining coset of \(D_0\) in \(D_2\), we bound the fraction of this product where **some** element of the coset fixes \(a+t_2\). A coset moving a coordinate imposes, after the input coordinate is fixed, a membership constraint in a multiplicative coset of \(\mu\) on a different output coordinate. This gives at most \(|\mu|\le(s-1)/p\) values. If all coordinates are preserved, on some one of them the field automorphism is nontrivial, since the coset acts nontrivially on the weight lines. A fixed vector requires \(z^{1-r^j}\in c\mu\) for the nonzero translated coordinate \(z\). Whenever \(r^j\not\equiv1\bmod p\), this gives at most \((s-1)/p\) values, by reducing the equation in the order-\(p\) quotient of the cyclic multiplicative group. This condition holds here for \(f=2,j=1\). Thus the sole remaining coset costs at most
\[
                      \frac{s-1}{3(s-\omega(s-1))}<1
\]
since \(\omega(s-1)\le(s-1)/2\). A simultaneous regular choice for all the images follows. Such a choice suffices in (4) regardless of the targets.

### 11.4. Characteristic three through dimension eleven

For \(6\le d\le11\), every odd Sylow of \(\mathrm{GL}_d(3)\) other than the defining one is abelian. In §3.1, \(m\ge2\) would require \(e\le5\). Factoring \(3^j-1\) for \(1\le j\le5\) leaves just \(p=13,5,11\) of orders \(e=3,4,5\) respectively. Their \(m\)'s are at most \(3,2,2\), all below \(p\). Thus the odd \(D_p\) of interest lie in the abelian normal \(T_p=O_p(R)\).

If any such \(T_p\) fails to commute with \(D_2\), it is noncyclic by §11.1, with rank at most \(m\) by the Sylow description. For \(p=13\) a 2-group on \(T_p/pT_p\) embeds in a plane Sylow times a line Sylow after adding trivial coordinates if necessary. The split plane has regular vectors since \((13-1)/(13-1)_2=3\), as in §4.1. For \(p=11\) the nonsplit plane has regular vectors since \((11+1)/(11+1)_2=3\). Both contradict the no-regular-orbit conclusion for \(H\).

The single possibility is \(p=5\), for which \(T=T_5=C_5^2\) because \(3^4-1=80\) has 5-part five. Every nontrivial weight has Frobenius orbit length four. One orbit would have a common nontrivial kernel on \(T\), so at least eight weights occur. Their total number divides \(d\) and is divisible by four, forcing \(d=8\) with eight weight lines. The image of \(D_2\) on \(T\) lies in a point stabilizer \(K\) as in (7). The stabilized point is nonzero, since the stabilizer of zero cannot be minimal in a faithful nontrivial action. The stabilizer of a nonzero vector in \(\mathrm{GL}_2(5)\) has order 20, so \(|K|\le4\).

Apply the coordinate argument of §11.3 with \(s=81,\ f=4,\ p=5\). The powers \(3^j\) for \(1\le j<4\) are all different from 1 modulo 5. At most three nonidentity cosets occur, and their combined cost is at most \(3\cdot16/(81-2)<1\). This proves (4). Together with the commuting case, the one-dimensional scalar case, §11.2, §11.3 and the unrestricted characteristic-two step of §3.3, induction up the stated chief series proves the first assertion of §11.

### 11.5. Order bound without subgroup enumeration

Suppose a smallest solvable counterexample to (1) has order \(<27{,}000{,}000=1728\cdot5^6\). Use the notation of §§2 and 11.1. The quotient satisfies (1), so the only issue is the current lifting step. We may assume it is outside the dimensions just proved. Thus \(r=3,d\ge12\) or \(r\ge5,d\ge6\), with \(d\ne7\). In particular \(h=|Q|<1728\). All relevant odd \(J_p\) are cores by §5. If their images all commute with \(D_2\), §3.2 applies. Otherwise (6) gives \(h\ge72\). This excludes \(3^{12},5^8,7^8,11^6\) and larger factors in the respective ranges, by multiplying by 72. Only \(r=5,7\) and \(d=6\) remain.

Take \(p\) with \(D_p\) not centralized by \(D_2\). Then \(T=O_p(R)\) contains \(D_p\) since the latter is the image of a normal \(p\)-subgroup. A cyclic \(T\) is impossible by §11.1, and \(T=C_p^2\) would require \(4\mid6\) by the orbit argument there. Thus \(p^3\mid h\), and \(8p^3\mid h\) by (6).

* For \(r=5\), \(h<1728\) leaves just \(p=3\). Thus \(v_2(h)\le5\), and (6) gives \(|J_2|\le8\). Section 5 supplies at least \((14/25)^3\) of the vectors for its translated target. For prime 3 the full linear Sylow acts on three copies of \(\mathbb F_{25}\) with eight labels, so the loss is at most \(3/25+1/64\). The other possible odd primes \(7,11,13,31,71\) contribute at most \(1/5^6+2/5^5+1/5^4+2/5^3\) in total by §3.1. The sum of all losses is strictly less than \((14/25)^3\).
* For \(r=7\), \(h<230\) leaves just \(h=216\) and \(p=3\). Here \(|J_2|\le2\), so at least \(6/7\) of the vectors give a regular vector for its image. The full linear 3-Sylow acts on two triples with two nonzero scalar labels. Taking all coordinates nonzero and each triple nonconstant in its labels gives free fraction \((6/7)^6(3/4)^2\), since a Sylow 3-subgroup of \(S_6\) is the product of the two cycles. The loss \(1-(6/7)^6(3/4)^2\) is below \(6/7\).

Translations preserve each count. This finishes the induction and the proof of the bound.

For a numerical cross-check, `python -u structural_bounds.py` produces `structural_bounds.json`. Its last table has eight rows, seven for \(r=5\) and one for \(r=7\). It discards primes absent from \(h\) and obtains minimum margin \(39991/1000000\). The first two tables check intermediate thresholds \(1728\cdot3^6\) and \(1728\cdot3^8\) using fewer dimension exclusions. The proof of the final threshold does not depend on those tables.

## 12. The six-dimensional step and a further bound

**Further result.** Dimension six over \(\mathbb F_5\) may be added to the chief series criterion in §11. The solvable order bound improves to **strictly less than 203,297,472**. The following argument again requires no finite subgroup enumeration.

### 12.1. Abelian odd cores in dimension six

Suppose \(d=6\) and each \(D_p\) for odd \(p\ne r\) lies in an abelian normal \(p\)-subgroup \(T_p\) of \(R\). If there is a noncommuting \(D_2,T_p\) pair, put \(T=T_p\). The nonabelian \(H\) of (7) embeds in the symmetric group on the weights of \(T\). Their number divides six. There must be six weight lines, since the 2-subgroups of \(S_3\) are cyclic. Thus \(H\) embeds in a Sylow 2-subgroup \(D_8\times C_2\) of \(S_6\), with \(D_8\) dihedral of order eight.

The stabilizer \(K\) of (7) contains no nontrivial normal subgroup \(N\) of \(H\). Indeed the same averaging argument applies to \(N\), since its fixed summand contains the stabilized point and the other summand has a vector moved by \(N\). If \(|H|=8\), (7) gives \(|K|\le2\). If \(|H|=16\), \(K\) meets the center of order four trivially. Equality \(|K|=4\) would imply \(H=KZ(H)\), abelian since \(K\) has order four. Hence \(|K|\le2\) again.

Now use the coordinate argument of §11.3 on these six weight lines. Every odd \(D_q\) centralizes \(T\), and the permutation image of \(D_2\) has order at most two. If the nontrivial coset only acts by field automorphisms and scalars within the coordinates, a nontrivial field automorphism there has order two, so \(f\) is even and \(j=f/2\). Since \(f\) is the order of \(r\) modulo the order \(p^b\) of a weight, \(r^{f/2}\equiv-1\bmod p^b\), by uniqueness of the involution in the units modulo an odd prime power. This gives the required nonidentity modulo \(p\). The same estimate, with \(p\ge3\), solves (4).

### 12.2. When the odd minima are cores over \(\mathbb F_5\)

For \(d=6,r=5\) only the prime 3 can have a nonabelian Sylow among the odd primes other than 5, by §3.1. Suppose all the relevant odd \(D_p\) lie in \(O_p(R)\). By §12.1 we need only treat a nonabelian \(T=O_3(R)\). Every absolute irreducible constituent of \(T\) has degree three by §11.1, since the degrees are all equal and the action is faithful. The nontrivial center \(Z(T)\) therefore has at most two weights. It cannot act by scalars over \(\mathbb F_5\). Consequently there are two weights exchanged by Frobenius. Every odd \(D_p\) centralizes this center, as does \(D_2\), since the effective group on the two weights is abelian and §11.1 excludes a noncommuting pair. All the actions are linear on the same three-space over \(\mathbb F_{25}\), using the field generated by \(Z(T)\).

In that space the 2-Sylow has regular fraction at least \((24/25)^3(2/3)\) by the split plane and line description of §4.1. The odd losses are at most \(3/25+1/64\) for 3, \(1/625\) for 13, and \(2/15625\) in total for 7 and 31. These are all the possible odd primes other than 5 by factoring \(25^j-1\) for \(j\le3\). Their sum is below the 2-fraction. This proves the assertion in the core case.

### 12.3. Reduction of the other cases over \(\mathbb F_5\) to three planes

It suffices to show that the odd minima in \(R\) are cores unless \(R\) preserves a decomposition into three planes over \(\mathbb F_5\), allowing permutations of the planes. Again only prime 3 is at issue. Two sufficient tests for core minima at 3 are an abelian Sylow 3-subgroup, or a chief series with all 2-chief dimensions at most five, by §5.

If all abelian normal subgroups are scalar, the proof of §11.2 still applies to each nonabelian \(P=O_b(R)\). Its central subgroup of order \(b\) is scalar, so \(b=2\) since \(|\mathbb F_5^*|=4\). Its constituent degree is a power of two dividing six, hence two, and the isometry quotient has order at most six. Thus there is at most one nonabelian prime core, and the argument through \(Z,F\) gives the second test.

Otherwise take a nonscalar abelian normal subgroup with \(t=2,3\) or 6 weights of common Frobenius length \(f\mid t\). Each orbit gives a space of dimension \(6/t\) over \(\mathbb F_{5^f}\). The same field argument as in §11.3, now allowing weight multiplicities, puts \(R\) in the group permuting \(t/f\) such spaces and acting semilinearly between them.

* For \(t=2,f=1\) the ambient group has 3-part \(3^2\), from the two copies of \(\mathrm{GL}_3(5)\). For \(t=2,f=2\) it is \(\Gamma\mathrm L_3(25)\). A Sylow 2-subgroup of the linear part has an abelian normal diagonal subgroup of rank three and quotient of order two by the plane and line description. The field automorphisms add another factor two. Every elementary abelian 2-section therefore has rank at most five.
* For \(t=3,f=1\) there are three planes. For \(t=3,f=3\) the ambient group is \(\Gamma\mathrm L_2(125)\), with field group of odd order and linear 2-Sylow of diagonal rank two extended by a swap. Every elementary abelian 2-section has rank at most three.
* For \(t=6,f=1\) the ambient group has 3-part nine from \(S_6\). For \(f=2\) there are three planes. For \(f=3\) there are two semilinear lines over \(\mathbb F_{125}\), giving 3-part nine since \(3\nmid124\). For \(f=6\) the group of semilinear maps of one line has cyclic scalar kernel and cyclic quotient, giving 2-section rank at most two.

For the section bounds, a 2-section can be taken inside a Sylow 2-subgroup by lifting it from a Sylow of its numerator. In a group extension the ranks of elementary abelian sections are bounded above by the sum of the corresponding bounds in kernel and quotient, by intersecting the numerator with the kernel. This justifies the bounds also for subgroups of the displayed ambient groups.

### 12.4. Three permuted planes over \(\mathbb F_5\)

Irreducibility makes the permutation action of \(R\) on the planes transitive. Its image is \(C_3\) or \(S_3\), both with trivial minimal 2-intersection. The projection argument of §11.1 shows that \(D_2\) preserves each plane individually. The only relevant odd prime is 3, from the order of \(\mathrm{GL}_2(5)\) and the permutations. We can choose bases on the three planes in which \(D_3\) lies in \(C_3\wr C_3\), the Sylow 3-subgroup of the group preserving this decomposition. This follows by Sylow conjugacy in that group. A plane \(C_3\) acts freely on its nonzero vectors.

Work through the three planes in order. On any one plane, any 2-group image has at least eight vectors satisfying its individual target condition up to conjugacy. In the reducible case use both coordinates nonzero after splitting into two invariant lines. In the irreducible case all nonzero multiples of the orbit of a nonzero target work, spanning at least two directions. A zero target allows every vector. Translation leaves the count unchanged. After choosing a component, transport the target by the chosen conjugator and pass to the subgroup fixing the translated component, as in §5. Further conjugation in this subgroup preserves all previous containments.

At each plane avoid zero relative to \(t_3\). On the last plane also avoid the at most three values that put its translated component in the \(C_3\)-orbit of the first translated component, using the chosen identifications. This removes at most four of the eight choices. In the resulting triple no nontrivial cycle of the planes can fix the vector, and the base acts freely. This solves (4), completing the proof in characteristic five and dimension six.

### 12.5. Solvable order bound of \(1728\cdot7^6=203{,}297{,}472\)

Repeat the smallest-counterexample argument of §11.5. The remaining dimensions start at 12 for \(r=3\), eight for \(r=5\), and six for \(r\ge7\). Prime dimensions are excluded. Thus \(r^d\ge7^6\), so \(h=|Q|<1728\) and the odd \(J_p\) are cores. With \(D_p\) not commuting with \(D_2\) we have
\[
  8p^2\mid h,\quad |J_2|\le 2^{v_2(h)-2},
  \quad\text{and if }4\nmid d\text{ then }8p^3\mid h .
\]
Here the last implication is exactly the normal-core argument in §11.5. The necessary \(h\ge72\) rules out \(r\ge13\) and dimensions from 14, 10, 8, 7 onwards for \(r=3,5,7,11\), respectively. In the following list \(h\) is bounded by \(\lfloor(203297472-1)/r^d\rfloor\).

* For \(r=11,d=6\) and \(r=5,d=9\), \(h\le114,104\) respectively. Both are below \(8\cdot3^3\).
* For \(r=3,d=12\), \(h\le382\), so \(h=200\) since \(p\ge5\). The 2-group has order at most two, giving fraction at least \(2/3\). The sole active odd prime 5 has image of order at most 25, hence abelian. At most two nontrivial irreducible constituents suffice to kill its image, each of dimension at least \(\operatorname{ord}_5(3)=4\), so the loss is at most \(2/81\).
* For \(r=5,d=8\), \(h\le520\), so \(v_2(h)\le5\). If \(v_2(h)=5\), the odd part must be nine and the odd loss is at most \(2/25<(14/25)^3\). Otherwise the 2-fraction is at least \((14/25)^2\). By §3.1 the total odd loss is at most
\[
   \frac4{25}+\frac1{64}+\frac1{5^6}+\frac2{5^5}
   +\frac2{5^4}+\frac2{5^3}+\frac1{5^8}+\frac1{5^7}
   =\frac{4888609}{25000000}<\left(\frac{14}{25}\right)^2 .
\]
  The primes in order are \(3\) (first two terms), \(7\), \(11,71\), \(13\), \(31\), \(313\), \(19531\). For 3 the permutation part in four coordinates is a single 3-cycle.
* For \(r=7,d=6\), \(h<1728\). The requirement \(8p^3\mid h\) leaves \(p=3\) or \(p=5,h=1000\). A Sylow 5-subgroup of \(\mathrm{GL}_6(7)\) is cyclic by §3.1, ruling out the latter by §11.1. Hence \(216\mid h\). The only possible additional relevant odd prime is 5, costing at most \(1/7^4\). We have \(v_3(h)\le4\) and \(|J_2|\le8\). If \(T=O_3(R)\) is abelian, §12.1 applies since every relevant odd \(D_p\) is in an abelian normal subgroup.

For the last case assume \(T\) nonabelian. Its order is 27 or 81. In a Sylow 3-subgroup of \(\mathrm{GL}_6(7)\) it acts on two triples, each by a subgroup of \(C_3\wr C_3\). Both projections are nonabelian. In fact the absolute irreducible constituent degrees for the normal \(T\) are equal by §11.1, and they must be three by noncommutativity and faithfulness. Each triple image therefore has order 27 or 81.

For any such image of order 27 there are at least 270 free triples. To see this, its diagonal subgroup has order nine. It contains no nonidentity element supported on just one coordinate, since cycling would generate all 27 diagonal elements. Thus every triple with exactly two entries nonzero is free. On full support, using two scalar cosets, all nonconstant label triples are free. This gives \(3\cdot6^2+6^3(3/4)=270\). If both projections have order 27, the total odd loss is at most
\[
                    2\cdot73/343+1/7^4<24/49.
\]
The regular 2-fraction is at least \(24/49\) for order at most eight by the plane and reflection argument of §6. If a projection has order 81 it is faithful. Only that triple needs to be free for \(T\), so the total odd loss is at most
\[
                    1-(6/7)^3(3/4)+1/7^4<(6/7)^2.
\]
Here \(8\cdot81\mid h\), whence \(v_2(h)\le4\) and the 2-group has order at most four, giving the required fraction \((6/7)^2\). Freeness for \(T\) suffices for \(D_3\le T\). This completes the proof of the bound.

The independent rational check `python -u six_bounds.py` records 16 numerical cases and the cyclic exclusion in `six_bounds.json`. It checks the inequality for the worse of the two relevant 3-projection bounds when \(81\mid h\) and the order-27 bound otherwise. The least margin in its table is \(153/2401\). These integers are parameter counts for the proof, not counts of groups.

## 13. All six-dimensional chief factors

This section removes the restriction to \(\mathbb F_5\) in §12 and gives the final order bound. We use (4) for the faithful irreducible image \(R\) from §11.1. The local assertion is already proved over \(\mathbb F_3,\mathbb F_5\), so take \(r\ge7\) prime. As before, only \(p\ne r\) matters in (4).

### 13.1. Odd cores

Suppose every relevant odd \(D_p\) lies in \(T_p=O_p(R)\). For \(p\ge5\), \(T_p\) is abelian since \(p\nmid6\). By §12.1 it remains to consider nonabelian \(T=T_3\). Its absolute constituent degrees are three, so \(Z(T)\) has one or two weights.

If there are two, all the odd images centralize \(Z(T)\), and \(D_2\) does too by §11.1 since the weight permutation action has order at most two. Thus we can work on two invariant three-spaces over \(\mathbb F_r\) or on one three-space over \(\mathbb F_{r^2}\), according to Frobenius. Apply §4.1–§4.2. The large-field calculation in §4.1 uses only the field size and applies unchanged to the odd prime power \(r^2\ge49\). For the two-space case apply the result in sequence, transporting the 2-target and restricting to the stabilizer of the first component as in §5. For odd primes use the full images on the two components and require regularity on both. This argument with transported targets would also work one group at a time for each of the primes.

Suppose now that \(Z(T)\) is scalar. In particular \(r\equiv1\bmod3\), and each absolute three-dimensional constituent for \(T\) is faithful, since its kernel misses the center and any nontrivial normal subgroup of a finite 3-group meets the center. If \(T\) has class two, the pairing argument in §11.2 gives \(T/Z(T)=C_3^2\), with \(R\) acting through \(\mathrm{SL}_2(3)\). Indeed the pairing proof only uses class two and a faithful scalar center on the constituent. Project \(M_2\) to \(R/Z(T)\), placing it inside a minimal 2-intersection there. Every such minimum centralizes \(T/Z(T)\) by (3), since a 2-subgroup of \(\mathrm{SL}_2(3)\) is free on the nonzero vectors of that plane. Consequently \(D_2\) centralizes \(T\) by the coprime commutator argument of §3.3 applied modulo \(Z(T)\).

For clarity about other odd primes in this last situation, if \(D_2\) commutes with \(T\) but fails to commute with some \(T_p\), \(p\ge5\), apply §12.1 to that \(T_p\) as the chosen abelian normal subgroup. Its proof requires only that the other odd images centralize that subgroup, which holds for distinct normal cores. This observation also applies whenever we deduce that \(D_2\) centralizes \(T\) below.

Suppose the class of \(T\) is at least three. In a faithful three-dimensional constituent take the weights of its abelian noncentral characteristic subgroup \(\gamma_{c-1}(T)\), as in §11.2. There are three lines permuted transitively by \(T\), since the subgroup cannot act by scalars in a faithful representation. The permutation kernel is diagonal abelian of index three. There is only one abelian subgroup \(U\) of index three in \(T\). Indeed two distinct ones would generate \(T\), with their intersection central of index nine, forcing class at most two. Thus \(U\) is characteristic in \(T\) and normal in \(R\).

If \(D_2\) centralizes \(U\), then it centralizes \(T\). Indeed \(C_T(U)=U\) since \(T\) is nonabelian, so \(T/U\) embeds by conjugation into \(\operatorname{Aut}(U)\). Centralizing \(U\) implies that \(D_2\) acts trivially on this image. Apply the coprime commutator argument again. Otherwise the proof of §12.1 concerning \(H,K\) applies to \(U\), giving six distinct weight lines and an action of \(D_2\) on them of order two. Their Frobenius length is a power of three since \(r\equiv1\bmod3\) and divides six, so is 1 or 3. In the latter case the permutations centralizing Frobenius lie in \(C_3\wr C_2\), which has 2-part two, contradicting the nonabelian \(H\) of §11.1. The six lines therefore split over \(\mathbb F_r\).

Every other relevant odd \(D_p\), \(p\ne3\), acts diagonally. The action of \(T/U\) on the lines is faithful of order three. Choose line bases so \(T\) lies in the monomial group with scalar entries in \(\nu=(\mathbb F_r^*)_3\) and permutation part this cyclic group. This follows by Sylow conjugacy in the product of all diagonal scalars extended by that cycle action. The kernel of the weight action of \(D_2\) acts by coordinate 2-scalars. We require all coordinates nonzero at every active translate, including primes 2 and 3. There are at most \(\omega(r-1)\) forbidden values per coordinate. Indeed every active prime divides \(r-1\), including 3.

First choose one input coordinate and a different output coordinate interchanged by the nonidentity weight permutation of \(D_2\), avoiding its entire coset of possible fixing relations as in §11.3. This is possible since that coset excludes at most \((r-1)/3\) additional choices on the output. Fix any triple cycled by \(T/U\). At least one of its coordinates is still unassigned. Assign the others, then make the last translated entry for prime 3 differ in \(\nu\)-coset from one of its companions. This excludes at most \(|\nu|\le(r-1)/2\) additional values, which is affordable since \(\omega(r-1)\le(r-1)/2\). Fill any other coordinates respecting the nonzero requirements. This simultaneously kills the 2-stabilizer, the diagonal stabilizers and the cyclic permutation in \(T\). It proves (4) in the odd-core case.

### 13.2. When an odd minimum need not be a core

We prove that for irreducible solvable \(R\) of degree six in odd characteristic \(r\ge7\), either every relevant odd minimum is a core or \(R\) preserves a system of three planes over the original field.

We need one auxiliary fact. Every finite solvable subgroup of \(\mathrm{GL}_j\) over an algebraically closed field of characteristic \(r\ge7\), for \(j\le3\), has all 2-chief factors of dimension at most two. In the reducible case pass to the subspace and quotient, whose common kernel is unipotent of odd order. For a subgroup of a direct product one may use a chief series through the kernel of one projection. That kernel embeds as a normal subgroup of the other projected group with its full conjugation action, so its chief factors come from that group. This also justifies applying the fact to subgroups of products. In the irreducible cases \(j=2,3\), a nonscalar abelian normal subgroup gives \(j\) lines, diagonal kernel and permutation quotient in \(S_j\). The diagonal 2-subgroup has rank at most \(j\). For \(j=3\) a 2-chief factor of dimension three inside this kernel is impossible. Filter by intersection with the subgroups of the ambient diagonal 2-group of bounded exponent \(2^i\), taking a common finite root-of-unity group. Each successive factor embeds as a submodule of the permutation module \(\mathbb F_2^3\). That module has a constant line, hence has no irreducible section of dimension three. In the scalar alternative use the proof of §11.2 over the algebraic closure, without Frobenius. The noncentral group in the Fitting subgroup contributes the plane \(C_j^2\), and the quotient embeds in \(\mathrm{SL}_2(j)\). For \(j=3\) the 2-part is eight and its Sylow is not elementary abelian, since there is only one involution. It cannot have an elementary abelian section of order eight. For \(j=2\) the quotient has 2-part two. This proves the auxiliary fact, including the immediate one-dimensional case.

If all abelian normal subgroups in \(R\) are scalar, apply the pairing proof of §11.2 separately to each nonabelian prime core. Their constituent degrees divide six, so only a 2-core of degree two and a 3-core of degree three can occur. Modulo the scalar center \(F/Z\) is a product of the corresponding planes, omitting any absent ones. The same inner-automorphism cancellation can be made in each commuting core, giving an embedding of \(R/F\) into \(\mathrm{SL}_2(2)\times\mathrm{SL}_2(3)\), of 2-part 16. All 2-chief dimensions are at most four.

In the other case, take a nonscalar abelian normal subgroup with \(t\) weights and common Frobenius length \(f\). As in §12.3 use the ambient semilinear groups on the orbit sums.

* If \(t=2,f=1\), the subgroup \(R_0\) preserving both three-spaces has index at most two. The auxiliary fact bounds its 2-chief dimensions by two. A 2-chief factor of \(R\) inside \(R_0\) has dimension at most four. Take one simple \(R_0\)-submodule of the factor and its at most two translates, which span by minimality. Each is a chief section for \(R_0\). The top quotient contributes at most one dimension.
* For \(t=2,f=2\), the Sylow 2-subgroup of \(\mathrm{GL}_3(r^2)\) has diagonal rank three extended by a swap since \(r^2\equiv1\bmod4\). Field automorphisms add at most one dimension, giving section rank at most five.
* For \(t=3,f=1\) or \(t=6,f=2\) we have three planes. For \(t=3,f=3\) the field group has odd order and a plane Sylow has a cyclic or rank-two abelian subgroup of index two, giving 2-section rank at most three.
* For \(t=6,f=1\) use the filtration of the diagonal 2-subgroup by bounded exponent as in the auxiliary fact. The permutation module \(\mathbb F_2^6\) has a constant line, so every irreducible section has dimension at most five. The permutation group itself has 2-part at most \(16\). For \(t=6,f=3\) the two semilinear lines give a diagonal rank bound of two, odd field groups and a possible swap. For \(t=6,f=6\) one semilinear line gives rank at most two.

Thus except for three planes there is a chief series with all 2-chief dimensions at most five. The odd minima are then cores by the argument of §5.

### 13.3. Three planes over any remaining prime field

As in §12.4, \(D_2\) preserves each plane. For odd \(p\ne r,3\) the same follows from the order of \(S_3\). For each odd \(p\ne r\), put the image into a Sylow of the decomposition-preserving group, independently for each prime. In each plane require a regular vector for the corresponding base Sylow. A split prime \(p\mid r-1\) costs \(2r-1\) vectors for the two axes and a nonsplit prime \(p\mid r+1\) costs one vector for zero. On the last plane exclude also the orbit of the first translated vector under the base group for 3, in its own plane identifications. This prevents the possible 3-cycle. The additional cost is bounded by \((r-1)_3^2\) if split or \((r+1)_3\) if nonsplit. All counts are valid for independent translates.

For each plane apply the plane part of §4.1 to the current 2-subgroup, restricting successively as in §12.4. If \(r\equiv3\bmod4\) this gives at least \((r^2-1)/2\) choices. If \(r\equiv1\bmod4\) with an odd split prime it gives at least \((r-1)^2/2\). With no odd split prime one may instead use \(2(r-1)\) choices, by the irreducible orbit or reducible two-line argument of §12.4. Here are the worst last-plane counts.

| \(r\) | 7 | 11 | 13 | 17 | 19 | 23 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Available at least | 24 | 60 | 72 | 32 | 180 | 264 | 392 |
| Excluded at most | 22 | 25 | 35 | 10 | 119 | 49 | 62 |

For \(r\ge31\) with no split prime the cost is at most \(\log_3(r+1)+(r+1)/2<2(r-1)\). Otherwise use the prime counts from §4.1. If \((r-1)_3=(r-1)/2\) then only 3 splits among the odd primes. In all other cases the extra orbit costs at most \(r^2/16\), also for a nonsplit 3 since \((r+1)/2\le r^2/16\). Hence the loss fraction is at most
\[
  \max\{2/31+1/4,\ 6/31+1/16\}+4/31^2
       <\tfrac12(30/31)^2 .
\]
This proves (4) on the three planes and completes dimension six for every odd prime field. Together with prime dimension seven, it proves the full assertion for solvable groups whose odd chief dimensions are all at most seven, allowing additionally all prime dimensions and dimensions through eleven in characteristic three.

### 13.4. Solvable groups of order below 675,000,000

**Claim.** Every finite solvable \(G\) with \(|G|<675{,}000{,}000=1728\cdot5^8\) satisfies (1), hence the question in the original Lean file.

Use the smallest-counterexample induction of §12.5, now excluding all dimensions through seven and all prime dimensions, and excluding dimensions up to eleven over \(\mathbb F_3\). Again \(h=|G|/r^d<1728\), so the odd \(J_p\) are cores. We retain the divisibility conditions of §12.5 for a noncommuting prime \(p\) and put \(a=v_2(h)-2\), so \(|J_2|\le2^a\). The remaining \((r,d)\) are \((3,12),(5,8),(5,9),(7,8)\). Indeed \(h\ge72\) and for \(r=3\) even \(h\ge200\), and one need only compare \(3^{14}\cdot200,5^{10}\cdot72,7^9\cdot72,11^8\cdot72\) with the claimed bound.

* For \((3,12)\) one has \(h\le1270\), hence \(a\le3\) since \(p\ge5\). Also \(13\nmid h\), since \(8\cdot13^2>1270\) and \(8\cdot5^2\cdot13>1270\). The total odd loss is bounded using the primes \(5,7,11,23,41,61,73,757,1093,3851\), obtained from the factors of \(3^j-1\) for \(j\le12\) after omitting 2 and 13. It is at most
\[
 \frac{3}{3^4}+\frac{2}{3^6}+\frac{2}{3^5}+\frac2{3^{11}}
 +\frac1{3^8}+\frac1{3^{10}}+\frac1{3^{12}}+\frac1{3^9}+\frac1{3^7}
 =\frac{25882}{531441}<(14/25)^3.
\]
* For \((7,8)\) one has \(h\le117\), so \(h=72\). The loss for the only relevant odd prime 3 is at most \(2/7<6/7\), sufficient for a 2-group of order at most two.
* For \((5,9)\) one has \(h\le345\) and \(8p^3\mid h\), hence \(h=216\). For the 3-action the full linear Sylow has four \(\mathbb F_{25}\) coordinates and one permutation triple, with one unused dimension. Its loss is
\[
                 L=1-(24/25)^4(63/64)<(14/25)^3 .
\]
  This also bounds the 3-loss in dimension eight. Here \(a=1\) suffices.
* For \((5,8)\) with \(a\le2\) the full odd loss estimate in §12.5 works. For \(a=3\) the possible \(h\)'s are \(288,864,1440,1568\). The only relevant odd prime is 3 or 7, giving loss at most \(L\) or \(1/5^6\) respectively. For \(a=4\), \(h=576\) and the odd loss is at most \(2/25<(14/25)^4\). Indeed the odd part of \(h\) must be an odd multiple of some \(p^2\) with \(p\ne5\). The only case \(a\ge5\) is \(h=1152\).

**The case \(r=5,d=8,h=1152\).** The only odd constraint is for 3. The noncommuting \(T=O_3(R)\) must be \(C_3^2\), since \(9\) is the full 3-part and a cyclic \(T\) would give a regular orbit in §11.1. The effective 2-action of \(D_2\) on \(T\) lies in the stabilizer of a nonzero vector in \(\mathrm{GL}_2(3)\) by (7). The stabilizer of the zero vector is never minimal for a faithful nontrivial group. This point stabilizer has order six, so the effective action has order two. The weights of \(T\) occur in Frobenius pairs. A single pair cannot be faithful on \(T\), hence there are four or eight weights by divisibility. With eight lines the one-coset argument of §11.3 applies directly with \(f=2,\ s=25,\ p=3\).

With four weights there are two planes over \(\mathbb F_{25}\), permuted semilinearly by \(D_2\). Each needs a nonzero coordinate vector relative to the 3-translation, sufficient for a trivial stabilizer in the scalar action of \(T\) on both together. If the planes are individually preserved, a Sylow 2-subgroup of \(\Gamma\mathrm L_2(25)\) consists of the two coordinate scalar groups of order eight, the swap and simultaneous fifth-power Frobenius. Its order is \(8^2\cdot2\cdot2=256\), the full 2-part. It has a free orbit. Take two nonzero entries in scalar cosets labelled \(0,1\) in \(\mathbb Z/3\) using a generator of the field units. Swapping and negating the labels generate four distinct ordered pairs, so the only possible stabilizer is diagonal and is trivial. Thus on each plane there are at least 256 regular choices relative to the 2-translation, and just one prohibited vector for 3. Choose the two independently.

If some element interchanges the planes, the kernel of the permutation is \(C_{D_2}(T)\), since the weight action has order two. It acts linearly on each plane. The plane linear Sylow has order 128 and at least \(24^2(2/3)=384\) free vectors by the distinct-label test. Choose a first regular translated component avoiding its single prohibition. In the second plane at most 128 values can match that first component via some element of the swapping coset, since the possible outputs form an orbit of a linear 2-group on the second plane. Also exclude the single prohibition for 3. A regular second component remains. This completes (4) and proves the claim.

The command `python -u final_bounds.py` checks the plane counts, the numerical inequalities and the parameter enumeration, recorded in `final_bounds.json`. It finds ten cases for \((3,12)\), 29 for \((5,8)\) and one each for \((5,9),(7,8)\). The 40 fraction comparisons have minimum margin \(4567/390625\). The one structural row is marked separately and depends on the preceding argument over \(\mathbb F_{25}\).

### 13.5. What remains open

No general proof or counterexample was obtained. The first odd chief dimensions left by these sufficient conditions are eight in characteristic at least five and twelve in characteristic three. A concrete next step is to treat irreducible solvable \(R\le\mathrm{GL}_8(5)\) without the small-order assumption. The last calculation handles a normal \(C_3^2\) when 3 is the only relevant odd action. Higher-rank normal 3-groups and 3-minima outside the core require further control of the permitted 2-actions. The classification by weight multiplicities in §§11–13 may be useful, in particular when four planes are permuted and the 2-group can act on the planes themselves. Lifting through nonabelian minimal normal subgroups beyond §7 remains a separate obstacle in the nonsolvable case.

## 14. Round 2. A dimension-free lifting criterion and the exceptional fields

The Round 1 record ends at §13.5. In this section and the next, a **local conclusion** means (4), at an odd chief factor, in the notation of §§2 and 11.1. This suffices for (1) provided the other factors also admit their lifting steps. Independent right Sylows and all the prescribed targets in (1) are allowed.

**List lemma.** On a finite set, a permutation 2-group admits a coloring with trivial stabilizer from arbitrary lists of size at least three. For an odd prime \(p\), a permutation \(p\)-group needs only lists of size two. Here the colors may come from a larger common universe. Enlarge to a Sylow of the symmetric group, using disjoint rooted \(p\)-ary trees as in §3.1. Induct up a tree, retaining at least three inequivalent free assignments for \(p=2\), two otherwise. On a binary join the two child lists of orbit types give at least \(3\cdot 2\) ordered pairs of different types, hence at least three unordered types. On an odd join, reducing to two types per child, there are at least \(2^p-2\) nonconstant tuples and each cyclic orbit contains at most \(p\) of them. This gives at least two types. In both cases an assignment of free children with no cyclic symmetry of their types is free. The child types are computed in the ambient tree, ignoring the lists for equivalence. This proves the claim even if the child lists differ completely.

### 14.1. Combining *all* abelian odd cores

**Lemma.** Let \(R\) be as in §11.1. Suppose that for each odd \(p\ne r\), \(D_p\le O_p(R)\) and these relevant cores are abelian. The local conclusion holds in *every* dimension, with only the following cases reserved. For
\[
                   A=\prod_{p\ {\rm odd},\ p\ne r} O_p(R)
\]
nontrivial, let \(f\) be the common Frobenius orbit length of its weights. The reservations are \((r,f)=(5,2),(3,4)\).

Proof. We may assume \(A\ne1\). Write \(q=r^f\), \(t\) for the number of weights and \(m=d/t\). There are \(n=t/f\) blocks \(E^m\), with \(E=\mathbb F_q\). The action of \(A\) on each is by scalars. The normalizer in question permutes the blocks by semilinear maps, by the field argument in §11.3. In detail, on each rational isotypic block the algebra generated by \(A\) is the field generated by the character values. Transport between two such algebras is a field isomorphism over the prime field. This description also holds for the product of cores since it is abelian. Each weight has order equal to the exponent of \(A\), since the orders are equal by transitivity and the weights separate points. Thus \(f\) is the order of \(r\) modulo that exponent.

Work with \(v=a+t_2\) and transport every translation and target under any change of basis. To kill the odd stabilizers it suffices that, on every block, \(v\) avoid at most \(b=\omega(k)\) prescribed vectors, where \(k=(q-1)_{2'}\) is the odd part of \(q-1\). Indeed every relevant active odd prime divides \(k\), and nonzero at its translate on every block forces any fixing element of \(A\) to act identically everywhere. Here \(k\ge3\) and \(b\le k/3\), since \(3^b\le k\) and \(3^b\ge3b\).

If \(f\) is odd, by Sylow conjugacy in the full semilinear wreath product we can suppose \(D_2\) is in \(U\wr W\) where \(U\) is a Sylow 2-subgroup of \({\rm GL}_m(q)\) and \(W\) one of \(S_n\). Multiplication by the odd-order scalar group of size \(k\) acts freely on the nonzero \(U\)-orbits. In fact if \(u z=\lambda z\ne0\) with \(u\in U\), then \(\lambda\) has 2-power order. Give these orbits \(k\) colors so that this odd scalar group acts regularly on the colors, choosing a starting color on each bundle of \(k\) orbits. For a nonzero target component \(z\) allow the vectors \(\pm\lambda z\), where \(\lambda\) runs over the odd scalars. For a zero target start from any nonzero \(z\). Each color supplied by the positive choices has at least two representatives if \(-I\in U\), which holds because it is central of order two. After the prohibitions there are at least \(k-\lfloor b/2\rfloor\ge3\) colors. Apply the list lemma. Any element fixing the chosen vector preserves each block, and on that block it fixes the target since the chosen vector was a scalar multiple of its component or the target component was zero. Thus we even have containment without conjugating the target.

Suppose \(f\) is even. Then \(q\equiv1\bmod 4\). Put \(s=f_2\), \(\mu=(E^*)_2\), and \(u=r^{f/2}\). A linear Sylow 2-subgroup on \(E^m\) is the full diagonal \(\mu^m\) extended by a permutation Sylow, by \(v_2(q^j-1)=v_2(q-1)+v_2(j)\). It is normalized by the field group. Adding the field subgroup of order \(s\), and taking a wreath product with a Sylow of \(S_n\), realizes the full 2-part. After Sylow conjugacy we can therefore regard \(D_2\) as permuting \(mn\) **lines over \(E\)** with local maps in \(U=\mu\rtimes C_s\), where \(C_s\) acts by field automorphisms. Its permutation image is a 2-group. Avoid the forbidden component values separately on each line, at cost at most \(b\) values there.

Write \(a_-=(u-1)_{2'}\), \(a_+=(u+1)_{2'}\). Then \(k=a_-a_+\) and \(a_+>1\). Otherwise the exponent of \(A\) divides \(u-1\), contrary to the definition of \(f\). The involution in \(C_s\) fixes exactly \(a_-\) elements on the cyclic scalar labels \(E^*/\mu\) of order \(k\). Thus the number of free \(U\)-orbits on \(E^*\) is
\[
                         L=\frac{a_-(a_+-1)}s .
\]
Except for the two reservations, \(L\ge3\). For \(u\equiv3\bmod4\) we have \(s=2\), \(L\ge (u-1)/2\), and \(u=3,7\) have \(a_+=1\). For \(u\equiv1\bmod4\), \(L\ge(u-1)/(2s)\). For \(u\ge81\) use \(s\le2\log_3 u\) and \(u-1\ge12\log_3 u\), the latter by monotonicity of the difference starting at 81. Below 81 the exponent \(f/2\) is at most three. For odd exponent \(s=2\) and \(u\ge13\) suffices, leaving \(u=5\) for this congruence. For exponent two \(s=4\) and \(u=9,25,49\), of which only 9 is exceptional.

Each free orbit has \(|\mu|s\ge8s\) elements. At most \(b/(8s)\le k/(24s)\le L/16\) entire orbits can be lost on a line. At least three free colors thus remain if \(L\ge3\), by integrality. The list lemma gives a trivial permutation stabilizer, and freeness on every line kills the rest. This proves the lemma.

One consequence is a criterion for chief series with **no bound on the odd dimensions**. At each odd factor it is enough that the faithful action \(R\) have abelian odd cores and core minima at all odd primes other than the characteristic, and avoid the two reserved pairs when \(A\ne1\). For example the core-minimum requirement follows if all the 2-chief factors of \(R\) have dimension at most five (§5). The dimension of the factor being lifted need not be small. The test concerns the groups acting on the factors, and does not assert that arbitrary solvable groups satisfy it.

### 14.2. The reserved field of size 25 in degree eight

Assume the abelian-core hypotheses of §14.1 with \(d=8,\ r=5,\ f=2\). Here \(A\) is elementary abelian of exponent 3. The image \(H\) in its automorphisms of a containing minimal 2-intersection in \(R/A\) has a minimal stabilizer \(K=H_z\) containing the action of \(D_2\) on \(A\), by (3) and §11.1. If the latter action is trivial we may use §3.2. Otherwise \(H\) is nonabelian and \([H:K]\ge4\). Its faithful action on \(t\mid8\) weights forces \(t=4\) or 8.

For \(t=4\) we have \(|H|\le8,\ |K|\le2\), with two blocks \(E^2\). Use the last two paragraphs of §13.4 concerning the semilinear plane and the swapping coset. They need only that the permutation on weights has order at most two and there is one forbidden point on each plane. Both conditions hold here.

For \(t=8\) we have four lines over \(E\). In the same coordinates as the semilinear Sylow calculation of §14.1, the zero-free scalar labels are \(\mathbb F_3\), by taking a multiplicative generator modulo \(\mu\) of order eight. The action of \(D_2\) on labels is by permutations with signs (the fifth power induces negation). It agrees with its action on \(A\) in the following sense. Record the exponents of the scalar actions of \(A\) relative to the same primitive cube root in each coordinate. This embeds \(A\) as a subspace \(S\le\mathbb F_3^4\). The four coordinate forms on \(S\) are nonzero and distinct up to sign, precisely because the eight weights are distinct. Every element of \(H\) acts through a unique signed permutation preserving \(S\), since it acts on these four pairs of weights and they separate points. Its action on the exponent vectors is the corresponding signed permutation. The \(D_2\)-action on the labels is the restriction of this signed permutation representation to the image of \(D_2\) in \(K\). We can permute coordinates so \(H\le W=C_2^4\rtimes{\rm Syl}_2(S_4)\).

We use this finite lemma, checked by `signed_labels.py` without any catalog.

> For every such \(S\), every \(H\le W\) preserving \(S\) and every inclusion-minimal \(K=H_z\) on \(S\), there are at least 24 vectors of \(\mathbb F_3^4\) having trivial stabilizer in \(K\).

The computation constructs the signed permutations with permutation part preserving the partition into two pairs, and checks all products on all 81 vectors. Starting at the identity it adjoins every normalizing coset whose square lies in the current subgroup, checking closure of each result. Every finite 2-group is reached from the identity by index-two steps. The program generates every reduced row echelon basis with four columns and filters for the eight distinct signed columns. The subgroup preserving the row space is computed by testing the basis. For each invariant pair it computes the set of all point stabilizers on the subspace, removes those strictly containing another, and counts vectors on the **ambient** space with trivial stabilizer in each surviving subgroup.

| Quantity | Value |
|---|---:|
| Subgroups of \(W\) by orders \(1,2,4,8,16,32,64,128\) | 1, 43, 167, 215, 111, 31, 7, 1 |
| All subspaces / qualifying subspaces | 212 / 33 |
| Invariant pairs / triples with a minimal stabilizer | 1,232 / 1,639 |
| Distinct stabilizer subgroups / minimum regular label count | 97 / 24 |

Choose one of these label vectors. For each coordinate its prescribed label has eight nonzero representatives, of which at most one is forbidden for the 3-translate. A fixing element of \(D_2\) must be in the kernel on \(A\), hence diagonal linear, and nonzero entries force it to be the identity. This proves the local conclusion. The other exceptional field of §14.1 in degree eight is already covered by §11.4.

## 15. Round 2. All chief factors of dimension eight

**Theorem.** The local conclusion holds for **every** faithful irreducible solvable action of degree eight over an odd prime field arising in §11.1. In particular the chief series condition of §13.3 extends from seven to **eight**, keeping all the other allowances. No bound on the order of the group is used.

By §11.4 take \(r\ge5\). All odd normal prime-power subgroups of \(R\) are abelian by the degree-divisibility argument of §11.1. By §14 we only need to handle the possibility of a noncore minimum at an odd \(p\ne r\).

### 15.1. A nonscalar abelian normal subgroup

If \(B_0\) is such a subgroup, take the action on its \(t=2,4,8\) weights over an algebraic closure. Let \(Y\) be the permutation image of \(R\), \(K\) the kernel. A Sylow of \(Y\) for any odd prime is abelian, since this holds in \(S_8\). Moreover \(O_p(Y)=1\) for odd \(p\). It is characteristic in \(Y\), so it is normal in the transitive permutation group generated by \(Y\) and Frobenius. Its orbits have equal length dividing \(t\), necessarily one. Thus each minimal odd intersection in \(R\) lies in \(K\), by projection to \(Y\).

Such an intersection is minimal also in \(K\) for the restricted Sylow. Indeed one can lift a conjugator giving trivial intersection in \(Y\) and vary it on the left by \(K\). Throughout this coset, the intersections lie in \(K\) and run through every intersection of the restricted Sylow with its \(K\)-conjugates. This proves the assertion even when the original Sylow is not contained in \(K\).

We spell out the needed small linear fact. Over an algebraic closure of characteristic \(r\ge5\), a finite solvable irreducible group of degree at most four has core minima at every odd \(p\ne r\). For degrees one, two, three the proofs in §11.2 apply with no Frobenius needed. In degree four a nonscalar abelian normal subgroup gives two planes or four lines. The odd Sylows in the two-plane case are abelian, by taking finite fields of definition and using §3.1 on each plane. With four lines every 2-chief dimension is at most four, using the diagonal kernel and \(S_4\). In the scalar alternative the last part of the core-minimum argument of §11.3 works over the algebraic closure, with the same commutator pairing and order bounds. This proves the fact.

Each weight space has dimension \(8/t\le4\). The restriction to \(K\) on the full scalar extension is a sum of simple modules. Indeed the scalar extension of the irreducible \(R\)-module is semisimple, by the finite endomorphism field and separability, and the \(R\)-translates of a simple \(K\)-submodule span each simple \(R\)-module by normality. Thus \(K\) embeds in a product of its irreducible images of degrees at most four, using simple summands within the weight spaces. By §11.1 a minimal \(p\)-intersection projects into the core in each image. Its containment in the product of these cores puts it in a normal \(p\)-subgroup of \(K\), by intersecting that product with \(K\). Hence it equals \(O_p(K)\), which is normal in \(R\). This gives core minima in \(R\), as required.

### 15.2. Scalar abelian normal subgroups

Assume all abelian normal subgroups are scalar. Use the argument of §11.2. Write \(Z=Z(R)\), \(F=F(R)\). Only \(P=O_2(R)\) can be nonabelian, and if none is, \(R\) is scalar. Otherwise \(F=PZ\) and
\[
            B=F/Z\simeq P/Z(P),\qquad |B|=e^2,\qquad e=2,4,8.
\]
Here \(B\) is elementary abelian. If its exponent is \(2^j\) with \(j\ge2\), the preimage in \(P\) of \(2^{j-1}B\) is characteristic in \(P\), abelian by bilinearity of the commutator pairing, and noncentral in \(P\). This is impossible. Thus we have a nondegenerate alternating space \(B\) over \(\mathbb F_2\), with \(X=R/F\) embedded in \({\rm Sp}(B)\). No nonzero \(X\)-invariant totally isotropic subspace exists, by the same preimage argument. Every invariant subspace is nondegenerate, since its radical would be such an invariant subspace.

For \(e\le4\), or if \(B\) is reducible, \(X\) embeds in a product of symplectic groups of dimensions two and four, with total dimension at most six. Their odd Sylows are abelian. In dimension four the order is \(720=2^4\cdot3^2\cdot5\). In particular \(X\) has odd core minima. When lifting through \(B\), any abelian odd core has a regular vector for its image, giving core minima in \(R/Z\) by §11.1, and then in \(R\).

It remains that \(B\) has dimension six and \(X\) acts irreducibly. We claim \(|X|_2\le16\). A nontrivial abelian minimal normal subgroup of the solvable \(X\) has odd order by irreducibility in characteristic two. Its \(t\) weights have common Frobenius length \(f\ge2\), as \(\mathbb F_2^*=1\). The possibilities are as follows.

* For \(t=6\), the semilinear line groups and permutations have 2-part at most 16. Indeed \(f=2,3,6\) give respectively three field involutions and the 2-part of \(S_3\), a swap, or a field group of 2-part two.
* For \(t=3\) the ambient group is \(\Gamma{\rm L}_2(8)\), of 2-part eight.
* For \(t=2\) it is \(\Gamma{\rm L}_3(4)\). Its linear intersection \(X_0\) with \(X\) is normal of index at most two. On either absolute weight space the restriction to \(X_0\) is semisimple as in §15.1. All simple constituents on the full scalar extension have the same degree by transitivity under \(X\) and Frobenius, so that degree is one or three. The representation of \(X_0\) on one weight space is faithful, since the other is its Frobenius conjugate. In degree one for the constituents the 2-part is trivial. For a solvable irreducible group of degree three over the algebraic closure in characteristic two, a nonscalar abelian normal subgroup gives three lines with diagonal kernel of odd order. In the scalar alternative the pairing proof of §11.2 gives odd Fitting subgroup and a quotient in \({\rm SL}_2(3)\), of 2-part eight. This proves \(|X_0|_2\le8\).

This proves the claim. In particular all odd minima in \(X\) are cores, by §5. Since
\[
             |{\rm Sp}_6(2)|=2^9(2^2-1)(2^4-1)(2^6-1)=2^9 3^4\cdot5\cdot7,
\]
the only potential failure in the lift through \(B\) is a nonabelian \(T=O_3(X)\). The symplectic order formula follows by choosing a nonzero vector, a partner pairing to one, and then a symplectic basis of the orthogonal complement successively.

### 15.3. The noncore case, including a normal 3-group of order 81

Inside \({\rm GL}_6(2)\) put \(T\) in \(W=C_3^3\rtimes C_3\) on three \(\mathbb F_4\) coordinates, as in §3.1. Its order is 27 or 81. At order 27 its diagonal subgroup has order nine and contains no nonidentity element supported on one position, since a 3-cycle would generate the full diagonal from it. A vector of support two is therefore regular. The core-minimum lift applies.

Suppose \(T=W\). Its base \(U=C_3^3\) is characteristic. In fact an abelian subgroup containing an element outside \(U\) intersects \(U\) in a subgroup of the constant triples, so has order at most nine. Thus \(X\) normalizes \(U\) and permutes the three inequivalent \(\mathbb F_4\) coordinates by semilinear maps. Modulo \(U\), the ambient group is \(C_2^3\rtimes S_3\) with the involutions inverting the three scalar characters. Normalizing the cyclic 3-cycle subgroup modulo \(U\) requires the inversion bits to be constant, as a cyclic shift must fix their triple. Consequently \([X:T]\le4\). Its Sylow 2-subgroups are abelian, and \(O_2(X)=1\) by irreducibility in characteristic two. The projection of \(D_2\) to \(X\) is therefore trivial, giving \(D_2\le F\).

In \(R/Z\) the minimal 3-intersections map injectively into \(T\) as inclusion-minimal point stabilizers on \(B\), by (3). These have order three. On support three the stabilizer projects bijectively to the 3-cycle group, since all nonzero entries are in one scalar orbit. On support two only the scalar at the missing position survives. Smaller supports have stabilizers containing a support-two stabilizer. It follows that the projective image of \(D_3\) has order at most three, injecting into \(X\). For \(p\ge5,\ p\ne r\) the minimum is a core, hence scalar, by the preceding abelian lifts. Here the projective kernel in \(R\) is exactly \(Z\).

We can now require simultaneous regularity. Over an algebraic closure a noncentral involution in \(F\) is conjugate to its negative by an element of \(P\), by nondegeneracy of the pairing. Its fixed space has dimension four. There are at most \(2\cdot63\) such involutions since at most two scalar multiples of a given matrix square to the identity. Central involutions fix only zero. If \(D_2\) has no noncentral involution at all, the same bound \(126/r^4\) on its nonfree fraction still holds, since then at most zero is bad.

Consider a noncentral element \(g\in D_3\) of order three. Conjugation by \(g\) on \({\rm End}(V)\) permutes up to scalars the 64 basis matrices representing \(B\) from §11.2, since now \(e=8\). Its nontrivial order-three action on \(B\) fixes at most 16 elements, as a nontrivial irreducible 3-action over \(\mathbb F_2\) has dimension at least two. Each cycle on the 64 matrices contributes at most one dimension to the fixed algebra, so this algebra has dimension at most \(16+(64-16)/3=32\). An eigenspace of dimension \(j\) gives a matrix block of dimension \(j^2\) in that algebra by semisimplicity, so \(j\le5\). The order-three noncentral subgroups number at most three, since their elements lie in at most two nonidentity projective cosets with at most three cube roots of the identity in each, and each subgroup has two generators.

All scalar obstructions cost at most one point per prime dividing \(r-1\). Every nontrivial stabilizer in a prime-power group contains a subgroup of prime order. Thus even with independent translates the total excluded fraction is at most
\[
             126/r^4+3/r^3+\omega(r-1)/r^8
             \ \le\ 126/5^4+3/5^3+1/5^7 <1.
\]
This completes the noncore case and the proof in degree eight. Only the finite lemma of §14.2 uses an enumeration in this proof.

## 16. Round 2. A simultaneous coloring argument for nonabelian factors

Write \(S={\rm PSL}_2(q)\), \(q\ge4\) a prime power, and use the natural permutation of \(n\) copies in a wreath product. We prove the following results, independently of the solvable bounds.

1. For **every** \(S^n\le G\le S^n\rtimes S_n\), \(n\ge1\), translated synchronization holds. Thus the original question has a positive answer for these groups, with completely arbitrary permutation quotient. For \(q\ne7\), **all** intersections can simultaneously be trivial, even with independent left and right Sylows and the conjugator required to lie in \(S^n\). For \(q=7\) the odd intersections can be trivial, and the 2-intersection inclusion-minimal.
2. More generally suppose \(N=S^n\lhd G\), and in some identification of the factors the conjugation image is contained in \({\rm Inn}(S)^n\rtimes S_n\). If \(q\ne7\), it suffices that **\(C_G(N)\)** satisfy translated synchronization. In particular the centralizer can be any solvable group covered by our sufficient conditions. If \(q=7\), it suffices instead that \(G/N\) satisfy (1).

The condition on the action excludes arbitrary outer automorphisms. Section 18 below discusses an extension. Neither a bound on \(n\) nor solvability of the permutation image is assumed.

### 16.1. The local choices and why the colors work

First take \(S^n\le G\le S^n\rtimes S_n\). Fix the left and right Sylow families \(P_p,R_p\). One may also replace every \(R_p\) by \({}^b R_p\) for an arbitrary fixed \(b\in G\). We now vary \(x\in S^n\) acting on these right Sylows.

For each prime separately, choose \(U_p\in{\rm Syl}_p(S)\). There are independent changes by tuples in \(S^n\) putting the left and right Sylows in the form \(U_p^n\rtimes L_p\), \(U_p^n\rtimes M_p\), where \(L_p,M_p\) are their actual permutation projections. Indeed over a fixed permutation Sylow the displayed standard subgroup is Sylow, and a conjugator in its preimage reduces to a base tuple since the pure permutations in that Sylow normalize the standard subgroup. Thus in the comparison for \(p\) the effective coordinate tuple is
\[
                z_{p,i}=a_{p,i}\,x_i\,b_{p,i}\qquad (a_{p,i},b_{p,i}\in S)
\]
with arbitrary fixed twists. Give position \(i\) the color \(U_p z_{p,i} U_p\). Call a color regular if it has size \(|U_p|^2\), or equivalently \(U_p\cap{}^{z_{p,i}}U_p=1\). A regular color on each coordinate makes the intersection inject into the permutation group.

**Projection identity.** The permutation image of the intersection is exactly the stabilizer of this coloring in \(L_p\cap M_p\). Indeed an element with permutation \(\sigma\) and entries \(h_i\in U_p\) belongs also to the conjugated right subgroup precisely when \(z_{p,i}^{-1}h_i z_{p,\sigma^{-1}i}\in U_p\) at all positions and \(\sigma\in L_p\cap M_p\). The entry tests are independent and solvable exactly for matching double cosets. In particular it suffices to destroy all symmetries in an enclosing permutation Sylow chosen **independently for each prime**. This includes \(p\nmid |S|\), when the colors are singletons.

### 16.2. Deleting the children of a symmetric node

Here is a counting lemma addressing these simultaneous choices. At each position there are at least \(M\) options. For each prime \(p\) under consideration there is a separate Sylow \(p\)-forest on the positions (§3.1), and each option gives a nonempty set of at most \(b_p\) possible \(p\)-colors at that position. Each one color occurs in at most \(D_p\) options there. We want a choice of options such that **every** subsequent choice of one color from the indicated set gives a free coloring, for each forest. The ordinary case has \(b_p=1\). A sufficient condition, with \(y>0\), is
\[
 z_p=p\,b_p(D_p/y)^{p-1}<1,\qquad
 M\ \ge\ y+\sum_p \frac yp\left(z_p+\frac{z_p^p}{1-z_p^p}\right). \tag{8}
\]

For rigor, forbid at every internal node the possibility of assignments in its \(p\) children all in one orbit under the automorphism group of the child tree (the iterated cyclic wreath group). If none of these events happens the coloring is free, by induction from the leaves. For a subset \(T\) of positions let \(F(T)\) count option assignments avoiding all events with their full leaf set in \(T\). We prove \(F(T)\ge yF(T-\{i\})\) for every \(i\in T\) by induction on \(|T|\), with \(F(\varnothing)=1\).

Extending at \(i\) gives at least \(M F(T-\{i\})\) assignments before new events. A new event must be an ancestor of \(i\) for one of the forests. If each child has \(a=p^j\) leaves, keep one reference child not containing \(i\), deleting the other \(p-1\) children with leaf union \(B\). The assignment off \(B\) is counted by \(F(T-B)\). Pick reference colors in at most \(b_p^a\) ways. Each deleted child must match via one of \(p^{(a-1)/(p-1)}\) tree permutations and has at most \(D_p^a\) choices of options per matching. Thus at most
\[
 F(T-B)b_p^a\,p^{a-1}\,D_p^{a(p-1)}
 \ \le\ F(T-\{i\})\,\frac yp\, z_p^a
\]
assignments are lost, by the induction hypothesis applied to the \(|B|-1\) further deletions. There is at most one such ancestor per \(j\). The sum of \(z_p^{p^j}\) is at most \(z_p+z_p^p/(1-z_p^p)\), proving (8). This argument does not require any independence between forests.

We record two numerical uses for options of size \(M=2\), with \(D_p=1\), \(y=17/10\).

* For any primes \(p\ge7\), allowing \(b_p=2\), set \(z=14/y^6<1\). Then \(z_p\le z\) by monotonicity and the right side of (8) is at most
\[
             y+\frac{2y^{-5}}{(1-y^{-2})(1-z^6)}<2.
\]
Indeed \(\sum_{j\ge0} z_p^{p^j}\le z_p/(1-z_p^{p-1})\), and the same bound holds for the majorant in (8). Sum over odd integers starting at seven.
* For prime 5 and any primes at least 11 with \(b_p=1\), use \(w=5/y^4<1\). The bound is
\[
          y+\frac y5\left(w+\frac{w^5}{1-w^5}\right)
             +\frac{2y^{-9}}{1-1/y}<2.
\]
For \(p\ge11\) we used \(z_p<1/2\) and summed over all integers.

### 16.3. The large and intermediate fields

For \(N_0=|S|=q(q^2-1)/(2,q-1)\), let \(Q_p\) be the fraction of nonregular elements relative to the double cosets of \(U_p\). The same number applies for all twists. We can take
\[
       M=N_0(1-\textstyle\sum_p Q_p),\quad D_p=|U_p|^2,\quad b_p=1.
\]
The first bound is a union bound **only at one position**. Condition (8) then takes care of the unbounded number of positions.

Here are the elementary estimates we use, with \(r\) the characteristic.
\[
 \begin{split}
 Q_r&=1/(q+1),\\
 Q_2&\le (1+|U_2|/2)^2\big/\big(q(q+\epsilon)/2\big)
       \quad(q\text{ odd},\ \epsilon=1\text{ if }q\equiv1\bmod4,\ -1\text{ otherwise}),\\
 Q_p&\le 2(p-1)/(q(q-1))\qquad(p\ne2,r).
 \end{split} \tag{9}
\]
For the first formula use the upper unitriangular group. Its nonidentity elements each fix exactly one point on the projective line, and its normalizer is the point stabilizer. For the others, the split and nonsplit tori in \({\rm SL}_2(q)\) have orders \(q-1,q+1\) by the diagonal and norm-one constructions. Quotienting by the scalar center divides these by \((2,q-1)\). The involution inverting the torus in the projective group is represented by the determinant-one antidiagonal matrix in the split case. In the nonsplit case compose Frobenius on the quadratic field with multiplication by an element of norm \(-1\), obtaining determinant one and square scalar. This gives the full torus normalizer since it permutes the two eigenlines and their pointwise stabilizer is the torus. An odd nondefining Sylow lies in such a cyclic torus by order comparison. A nonidentity odd prime-order element in it has centralizer exactly that torus (inversion cannot centralize it), hence class size at least \(q(q-1)\). A nontrivial intersection forces its subgroup of order \(p\) into the other Sylow. Even using the union bound over the \(p-1\) elements and \(p-1\) possible images gives (9) after dividing by \(p-1\), since all generators hit together. For an involution in odd characteristic, a determinant-one lift has eigenvalues the two square roots of \(-1\) and the projective centralizer is the entire corresponding torus normalizer of order \(q-\epsilon\). A 2-Sylow there is dihedral (including order four), of the full 2-part by order comparison. It has \(1+|U_2|/2\) involutions, yielding the second estimate by counting hits.

For \(q\ge64\), \(D_p\le D=(q+1)^2\) for every prime. Summing \(p-1\) over the odd prime divisors of \(q-1,q+1\) costs at most \(2q\), by expanding the product of distinct primes on each side. Thus
\[
 \frac{M}{N_0}\ \ge\ 1-\frac{1}{q+1}-\frac{(q+3)^2}{2q(q-1)}
                          -\frac4{q-1}>\frac13 .
\]
Taking \(y=4D\) gives \(z_p\le p/4^{p-1}\le1/2\). The majorant in parentheses in (8) is at most \(2z_p\). Even summing over **all integers** at least two, the right side is at most \(4D+8D/3=20D/3<N_0/3\). This proves the required choice.

For \(8\le q<64\) except \(q=9\), the exact rational checks in `psl2_cells.py` verify (8) for the 20 prime powers. They use (9) except that for \(q=8,17,31\) direct double-coset counts give the available lower bounds \(416,1382,6643\), respectively. In these checks \(y\ge5\) and the total contribution of primes absent from \(N_0\) is less than one, since they are at least three and \(2\sum_{j\ge3}y^{2-j}=2/(y-1)<1\). The rational choices of \(y\) and strict upper bounds rounded *up* to thousandths are in `psl2_cells.json`. No groups of degree \(n\) are enumerated.

### 16.4. Small-field tables and unrestricted permutation degrees

We use the following exact finite facts at **one** coordinate. The order in the middle column is the order of the choices made.

| \(q\) | Primes in order | Regular colors in that order | Number of normalized family pairs |
|---:|---|---|---:|
| 4 | \(2,5,3\) | \(3,2,6\) | 3,600 |
| 5 | \(2,5,3\) | \(3,2,6\) | 3,600 |
| 7 | \(2,7,3\) | \(1,3,18\) | 50,176 |
| 9 | \(2,3,5\) | \(4,4,14\) | 129,600 |

The local color cells for a twisted variable \(a x b\) are the double cosets on \(x\) of the two Sylows \(a^{-1}U_pa,b U_pb^{-1}\). The actual names of the colors may be permuted. The following tests use only sizes of intersections, so such renaming is immaterial. Left and right multiplication on \(x\) allow us to fix the first pair of Sylows, and the other two pairs range independently.

* For 7 and 9, **every** regular first color allows at least two regular second colors, each of which allows at least two regular third colors with at least two elements per resulting triple intersection.
* For 4 and 5, for **every** regular first and second color pair, at least four elements remain after imposing regularity at 3, in at least two distinct 3-colors. Call the pair bad if fewer than two of those elements are outside a largest 3-color. There is at most one bad pair at that position. For either field there were 3,312 normalized choices with no bad pair and 288 with just one.

To verify the finite facts, `psl2_cells.py` generates all determinant-one matrices modulo signs, using the prime fields and the irreducible polynomials \(X^2+X+1\) over \(\mathbb F_2\), \(X^3+X+1\) over \(\mathbb F_2\), and \(X^2+1\) over \(\mathbb F_3\) where needed. It checks orders, inverses and field identities. Sylow growth uses the normalizer condition and checks the full prime part and closure. For each prime the regular-cell union in the standard pair is compared element by element with the test \(U_p\cap{}^x U_p=1\). For the list tests, all conjugates of a Sylow are generated and all ordered pairs used, subject only to the first-pair normalization. For 7 and 9 the bit indexed by a third-prime pair records whether two of its cells intersect a given prefix in at least two elements each. The bitwise test for two second colors accumulates the union of intersections with all preceding second colors. All counts in this section are independently reproducible with `python -B -u psl2_cells.py`.

For \(q=9\), apply the list lemma of §14 first to the 2-forest, then to the available 3-colors, then to the available 5-colors. The choices at each step leave the indicated lists on **all** positions for the next step. Retain two actual elements per position and use (8) for all primes at least seven. This settles 9. For \(q=7\) fix the unique regular 2-color, then use the lists for 7 and 3. Retain two elements for (8) at 5 and primes at least 11. This kills all odd intersections and gives regular 2-colors everywhere. We treat the remaining 2-permutation below.

For \(q=4,5\) we first ensure that **no bad pair occurs**. Partition the leaves of the 2-forest into bottom sibling pairs and any singletons. Partition the same positions by bottom groups of five in the 5-forest and any singletons. In each sibling pair designate one position, with at most three designated positions in each group of five. This is possible by Hall's marriage theorem, giving capacity three to each group of five and one to each singleton. Indeed \(k\) sibling pairs meet groups containing at least \(2k\) positions, whose total capacity is at least \(k\).

Take any free 2-coloring from the three colors, using §14. Swap colors within each sibling pair as necessary to avoid the first color of the local bad pair at the **nondesignated** position. The two colors differ, so this works, and the swaps are in the permutation Sylow and preserve freeness. Any singleton can avoid its first bad color with no restriction from the tree. In the 5-forest forbid the bad second color wherever the bad first color was used. Each group of five now has at least two unrestricted positions and all others have at least one choice. It has at least two inequivalent free assignments. Hold three positions fixed and vary the two unrestricted positions. The counts of one of the colors take three consecutive values, of which at least two are strictly between zero and five. Nonconstant assignments are free under the 5-cycle, and different counts give different orbits. Continue up by the odd list lemma. Singleton positions can take any remaining choice.

For each position the surviving elements in regular 3-colors now include **two disjoint pairs**, with different 3-colors within each pair. Indeed if the largest color has size at least two, pair two of its elements with two outside, and otherwise take any four. Treat these pairs as the two options for that position. For every prime at least seven, local colors distinguish actual elements bijectively, so the two options have disjoint color sets, each of size two. Apply (8) with \(b_p=2,D_p=1\) as in §16.2. It leaves one pair per position, either element of which is safe for all these primes irrespective of subsequent choices. Finally use the 3-list lemma on the two different colors of each retained pair. This completes all fields other than the deferred 2-condition for 7.

### 16.5. Minimality, centralizers and general normal extensions

For \(q\ne7\), §16.1 gives the asserted simultaneous triviality. For \(q=7\) first choose \(b\in G\) giving an inclusion-minimal 2-intersection in \(G/S^n\). Replace the right family by its conjugate by \(b\), then use §16.4. The resulting 2-intersection injects into the quotient, with image **equal** to the chosen quotient intersection. Indeed the one regular color is constant, so the projection identity imposes no permutation restriction. Any smaller intersection must also meet the base trivially, forcing regular colors on every coordinate. Its image is again the full corresponding quotient intersection. Quotient minimality and injectivity exclude strict containment. This proves statement 1 of §16.

In statement 2 put \(C=C_G(N)\), \(\pi:G\to G/N\). The quotient by \(C\) identifies with a group between \(S^n\) and \(S^n\rtimes S_n\), since \(N\) is centerless and its conjugation image is the full inner base. For \(q\ne7\) use the translated gluing theorem of §7 with normal subgroup \(C\).

Here are details for \(q=7\). In any coset modulo \(N\), write \(J_p\) for the intersection in \(G/N\) and \(I_p\) for the intersection upstairs. We always have
\[
                    \pi(I_p\cap C)=J_p\cap\pi(C).                 \tag{10}
\]
Indeed \(NC=N\times C\). The restriction of either Sylow to this normal direct product is Sylow and is the product of the restrictions to its two factors. Hence any element of the right hand side has its unique lift in \(C\) in both Sylows. This also verifies that it is independent of the choice of lift of the conjugator.

Choose a minimal quotient 2-intersection and, for every odd prime, a quotient intersection minimizing \(|J_p\cap\pi(C)|\). Using (1) in \(G/N\) attains a minimal quotient 2-intersection and preserves the odd minima of these sizes since \(\pi(C)\) is normal. Lift the chosen quotient element to \(b\) and apply the local construction with right Sylows conjugated by \(b\) in \(G/C\), varying the conjugator by \(N\). All odd intersections now lie in \(C\), giving minimality by (10).

For 2 the result still injects into \(G/N\) and maps **onto** \(J_2\). To see surjectivity, take \(j\in J_2\). In each Sylow the lifts of \(j\) form a coset of its intersection with \(N\). Their images in \(G/C\) therefore comprise every element of the projected Sylow with the specified permutation, since the full base Sylow occurs. The two cosets in \(G/C\) meet by the projection identity and the unique regular color. Two resulting lifts equal modulo both \(C\) and \(N\) coincide since \(C\cap N=1\). The same reasoning applies to any putatively smaller intersection, whose restriction to \(N\) must again be trivial. Quotient minimality finishes the proof.

For example this treats a normal direct power of \({\rm PSL}_2(7)\) with the indicated action below any solvable quotient satisfying our chief-factor conditions. The quotient may have nontrivial minimal 2-intersections. No assumption that the whole extension splits is needed.
