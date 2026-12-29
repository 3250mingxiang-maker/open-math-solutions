# Unipotent targets in large projective unitary groups

**Round 5 paper argument for review.** There exists an absolute \(n_0\) such that for \(n\ge n_0\) and every \(q\), **every projective unipotent target** in \(\mathrm{PSU}_n(q)\) satisfies Kourovka's inequality for every normal subset.

The [unbounded-support theorem](unitary_growth.md) reduces this assertion to bounded support. The point of this note is the latter case. In particular it is not valid simply to set \(r=2\) in the exponential estimates (22)–(23) in that proof. We use the [unitary cyclic product argument](unitary_cyclic.md), abbreviated UC, including its fixed-support case. At the other end of the proof a small overload on the neighbors of a set is charged to missing contributions at other neighbors. An iterated replacement of Jordan blocks supplies those missing contributions.

## 1. Full labels, weights and large minimal polynomials

Assume a sequence of failures with \(n\to\infty\). Pass to constant support \(r\) and fixed Jordan lengths \(\mu=(l_1,\ldots,l_k)\), all \(l_i\ge2\), outside the singleton 1-blocks of the unipotent target \(D\). Here \(b=\sum_i l_i\), \(r=b-k\) and \(L=\max_i l_i\). The identity is immediate and [the earlier transvection argument](unitary_transvection.md) treats \(r=1\), so assume \(r\ge2\). There are singleton 1-blocks, hence the full class does not split. Inversion preserves the class by its Jordan type.

Use the full labels of determinant one on both sides, with the weights in [§5 of the growth proof](unitary_growth.md). Join \(X,Y\) when some representatives have ratio \(x^{-1}y\) of full type \(D\). This *ordinary* relation is symmetric because \(D^{-1}\sim D\). A weighted transport suffices by projection and averaging. Equivalently replace each label by \(w(X)\) formal copies and each edge by all edges between the copies. By the symmetric independent-set criterion it suffices that
\[
                    \sum_{Y\in\Gamma(S)} w(Y)\ge\sum_{X\in S}w(X)     \tag{24}
\]
for every independent set of labels. Indeed any independent set of copies projects to such a set, and all copies of each neighbor occur. A loop gives all internal edges, including loops on the copies.

Fix a constant \(M\) larger than the UC threshold and \(2b\). A label with largest invariant-factor degree \(m>M\) has a loop. Use UC (1) on the first cyclic factor with the same input and output class, and with \(D\) padded to that dimension. Its support there is \(r\). Thus all members of \(S\) have \(m\le M\).

Two weight details will be useful. With \(\Omega,Z,h,e,v\) as in the growth proof, \(e\) equals the gcd of \(q+1\) with all elementary exponents, by [Schaeffer Fry and Vinroot, §2.2, recalling Macdonald's splitting formula](https://www.math.wm.edu/~vinroot/SURealClassesJGT_Revised.pdf#page=4). Also \(v\) is determined by \(n,h,e\). For each scaling \(z\) in the stabilizer of order \(h\), every invariant factor has the form \(J(t^h)\) with \(J\) self-dual. Realize it by a cyclic block shift on \(h\) orthogonal copies of a space of dimension \(\deg J\), with return map a cyclic unitary of polynomial \(J\). A cyclic vector in the first space proves cyclicity and the polynomial. The diagonal isometry with blocks \(1,z,\ldots,z^{h-1}\) conjugates this action to its \(z\)-multiple. Its determinant on all the summands together is \(z^{(n/h)h(h-1)/2}\). Its image modulo \(\Omega^e\) computes the translation up to inversion. Thus equal \(n,h,e\) suffice for equal weights.

## 2. Elementary changes

For a unitary prime \(p\) a token \(p^a\) means one elementary block at that prime of exponent \(a\). For a self-dual polynomial \(R=\prod p^{a_p}\) define a signed multiset \(\Delta_R\). At each prime in \(R\) remove \(b\) tokens \(p^{a_p}\) and insert one \(p^{a_p l_i}\) for each \(i\). Thus the change uses precisely \(b\deg R\) dimensions. If \(R=p_0(t^h)^a\) for a unitary prime \(p_0\) and \(h\mid(q+1)\), the change is an edge whenever the removed tokens are available. Indeed combine the tokens into \(b\) cyclic blocks \(R\) and apply [the transfer construction (20)](unitary_growth.md) with \(Z\) the unipotent of partition \(\mu\). A factor \(F(z)=(z-1)^l\) gives exactly \(R^l\) in (20). This includes every individual prime power by taking \(h=1\). Unused summands are unchanged.

For **each** possible invariant factor \(P\) of degree \(\le M\) fix a choice \(R(P)\): take one orbit of its roots under the unitary root map and the entire stabilizer of \(P\) in \(\Omega\), with its full multiplicity. As in §3 of the growth proof this has the preceding form and is fixed by that stabilizer. Fixing the choice for the same \(P\) throughout is important. There is no requirement to make choices equivariant between different polynomials.

Write \(c_P(X)\) for the number of invariant factors equal to \(P\), and
\[
         \alpha=\frac1{4M^2},\qquad
         t_P(X)=(c_P(X)-\alpha n)_+,\qquad
         \rho_P(X)=\frac{t_P(X)}{\sum_{\deg Q\le M}t_Q(X)}.           \tag{25}
\]
We use \(\rho\) only where the denominator is positive. For \(m(X)\le M\), at most \(M\) polynomials occur by divisibility and the number of factors is at least \(n/M\). Thus the denominator is at least \(3n/(4M)\). A positive \(\rho_P\) provides enough disjoint copies for the edge
\[
                               X\longmapsto X+\Delta_{R(P)}.           \tag{26}
\]

Here are precise stability facts. Changing a bounded number of tokens by insertion or deletion changes every last position where a fixed prime power divides the invariant factor by at most the number of changes. Consequently the middle of any long run of a given \(P\) survives: more precisely, after \(C\) edits at least \(c_P(X)-2C\) positions still equal \(P\), by testing all prime powers including those originally absent. Interchange the two labels to get the absolute difference bound \(2C\). This statement uses lists padded by 1. In particular within any **fixed** number of edits of \(m(X)\le M\), (25) is defined for large \(n\) and each \(\rho_P\) changes by \(O(1/n)\). Only \(M\) distinct polynomials of degrees at most \(M\) occur in each list, and each numerator changes by a bounded amount. All constants in this note can depend on \(M,\mu\) and the prescribed edit bound, but are independent of \(n,q\).

Every edge (26) used with positive probability preserves weight. A scaling stabilizing either label must fix \(P\) since the long run survives in both. It therefore fixes the entire change, so both stabilizers agree. All removed token types remain in the original supply and all inserted exponents are multiples of the corresponding old ones. The gcd determining \(e\) stays the same. Section 1 gives equality of \(w\). For each fixed \(P\) the shift (26) is injective on its domain by multiset subtraction.

## 3. Where an overload can occur

From each \(X\in S\) send \(w(X)\rho_P(X)\) along (26) for every \(P\) of positive probability. Let \(U(Y)\) be the sum received at each \(Y\in\Gamma(S)\). All neighbors have weight at least one. At any neighbor reached by (26) the weight is at most \(M\). For each \(P\) there is at most one contribution, equal to \(w(Y)(\rho_P(Y)+O(1/n))\). Moreover even a contributing \(P\) with \(\rho_P(Y)=0\) must still occur in \(Y\), by stability, so there are at most \(M\) contributions. Hence
\[
                              U(Y)\le w(Y)+O(1/n).                    \tag{27}
\]
If \(U(Y)>w(Y)\), at least two distinct polynomials \(P_1,P_2\) contributed, each still having at least \(\alpha n-O(1)\) repetitions in \(Y\).

Call such a neighbor overloaded. We show that each overloaded \(Y\) leads, in a bounded number of edits, to a neighbor \(Y_*\) with
\[
                       w(Y_*)-U(Y_*)\ge 1/(4M),                      \tag{28}
\]
and that at most a bounded number of \(Y\)'s lead to any one \(Y_*\). This will prove (24) for large \(n\).

Pick one contributing source \(X\in S\), and choose \(P\) with \(\rho_P(X)\ge1/M\). Put \(R=R(P)\). For every label \(Y'\) within the bounded construction below, \(\rho_P(Y')\ge 1/(2M)\) for large \(n\). Whenever we have an edge from a current \(X'\in S\) to \(Y'\), test the *single* proposed predecessor
\[
                                  X''=Y'-\Delta_R.                    \tag{29}
\]
If this is not a member of \(S\), including when subtraction is impossible, the \(P\)-contribution to \(Y'\) is missing. If no mass arrives at all at \(Y'\), (28) holds. Otherwise the proof of (27), omitting that term, gives (28) by weight preservation and stability. In this case stop with \(Y_*=Y'\). In the remaining case take \(X''\in S\) as the new current source. The test requires no edge in the reverse direction apart from the known uniqueness of a possible contributor.

## 4. Forcing a missing predecessor

We give a finite procedure for the tests, so no limit on a path of uncontrolled length is being assumed. Among the elementary tokens of \(P_1,P_2\) choose one \(T\) with \(T\ne R\) as a polynomial. Such a token exists since the two polynomials differ. There are linearly many copies of \(T\) in \(X\) by stability. Choose a prime \(p\) where
\[
                              a=\nu_p(R)\ne d=\nu_p(T)
\]
with either exponent allowed to be zero. Let \(A=\max(a,d)L>a\). At first use the forward edge \(+\Delta_T\), testing (29) after each step. If every test succeeds, each paired step changes the count of \(p^A\) by **exactly** the multiplicity of \(L\) in \(\mu\), with positive sign for \(d>a\) and negative sign for \(d<a\). The largest exponent from the smaller of \(a,d\) is strictly below \(A\), and neither removal exponent is \(A\).

Put \(J=2b+2\) and \(H=J^{M+2}\). If at least \(H\) copies of \(p^A\) are present to start with, proceed to the next stage at once. Otherwise in the negative case at most \(H\) consecutive tests can succeed before a negative count would be necessary. In the positive case after at most \(H\) successes we have at least \(H\) copies. The forward moves are always available for these boundedly many steps since \(T\) had a linear supply. If \(A>M\), already one copy contradicts membership in \(S\).

Now suppose there are at least \(J^k\) copies of \(p^u\) at a current source, \(u>a\), initially \(u=A,\ k=M+2\). Take \(J^{k-1}\) forward moves \(+\Delta_{p^u}\), still testing (29) each time. Each successful pair consumes at most \(2b\) copies of \(p^u\), so the forward moves are available. Each success creates at least one \(p^{uL}\), since \(uL>aL\) excludes any cancellation from \(\Delta_R\). After the batch replace \(u,k\) by \(uL,k-1\). In at most \(M\) batches \(u>M\), which cannot occur in \(S\). Thus a test must fail. This proves termination within a bound depending only on \(M,\mu\). The powers used in forward moves have degrees bounded by \(M\) whenever the source is in \(S\), and the number of tokens edited per step is bounded. This justifies all stability estimates used to reach (28).

Finally \(P,P_1,P_2\) still occur among the factors of \(Y_*\) of degrees \(\le M\), so there are at most \(M^3\) choices for them. Record also which of the two initial marks supplied \(X\), the choices of \(T,p\) (bounded by their degrees), and the finite sequence of operations including the position of the failed test. The fixed rule \(P\mapsto R(P)\) and these data determine every signed change. Subtract the net change from \(Y_*\) to recover \(Y\). Thus the number of overloaded neighbors charged to one \(Y_*\) is bounded independently of \(q,n\).

Summing (27) on overloaded neighbors costs at most a constant times their number divided by \(n\). By (28) and bounded multiplicity the total unused capacity at other neighbors is at least a fixed positive constant times that number. For large \(n\) this proves \(\sum U(Y)\le\sum w(Y)\), i.e. (24). This contradicts failure and proves the stated unipotent result.

**Scope.** This uses that the multiplier is unipotent after removal of a central scalar. In particular the old exponents divide the new ones in (26), and the largest exponent grows in §4. The proof by itself gives no corresponding statement for a general semisimple multiplier. No numerical dimension bound is extracted.
