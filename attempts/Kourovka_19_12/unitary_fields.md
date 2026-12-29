# All targets over sufficiently large fields, uniformly in unitary dimension

**Round 5 paper argument for review.** There exists an absolute \(Q_*\) such that **every** simple \(\mathrm{PSU}_n(q)\) with \(q\ge Q_*\) is conjugacy-expansive. No numerical value is obtained. In particular the quantifiers differ from [the earlier fixed-dimension result](type_A.md). The field bound here is independent of the dimension. The proof includes projective homologies, for which the general support-at-least-two cyclic product statement would be insufficient.

Suppose there are failures with \(q\to\infty\). By the fixed-dimension result we may assume \(n\to\infty\). By [the unbounded-support argument](unitary_growth.md), denoted UG, we may fix the support \(r\). By [the unipotent argument](unitary_unipotent.md), denoted UU, we may assume that after normalizing the dominant scalar the target has an eigenvalue other than 1. Thus \(r\ge1\). We write UC for [the cyclic product argument](unitary_cyclic.md).

Use the two lists of full unitary labels in UG §5. In particular \(g=cD\in SU_n(q)\), \(\beta=\det D=c^{-n}\), the determinants on the lists are \(1,\beta\), and the edge condition is \(x^{-1}y\sim D\) under full unitary conjugation. The multiplier has a singleton 1-block. From the other list one uses \(D^{-1}\). The weight \(w\) at a label is a positive integer bounded by the degree of **each** invariant factor. The projection in UG §5 makes a transport with these margins sufficient. Write \(D_0\) for \(D\) with its singleton 1-blocks removed and \(b=\dim D_0\le2r\). Either direction uses this same \(b\).

Choose a constant \(M\ge 3r+2\) larger than the UC threshold. Call a label low if its largest invariant-factor degree \(m\) is at most \(M\), and high otherwise. All constants in §§1–2 may depend on \(M,r\). We first cover all low labels on both sides, then send all remaining noncyclic labels to the next higher node of a tree. The last step matches the cyclic labels. We will need bounds valid even for dimensions much larger than any function of the field size.

## 1. Many changes at a repeated polynomial

For each monic self-dual \(P\) of degree \(2\le d\le M\), suppose there are \(b\) copies of this cyclic summand. Fix any \(a\in\Omega\) different from \(P(0)\). Take **all** monic self-dual \(Q\) of degree \(d\) with constant \(a\), coprime to \(P\). There are
\[
                           q^{d-1}-O_M(q^{d-2})                      \tag{30}
\]
choices. More generally we can require \(Q(\alpha)\ne u_\alpha\) at any bounded number of additional nonzero points of the algebraic closure with prescribed values. Each equality costs at most \(q^{d-2}\). Indeed the coefficient space with fixed leading and constant coefficients is affine of dimension \(d-1\) over \(\mathbb F_q\). Evaluation is nonconstant at every nonzero point. For \(d=2\) vary the middle coefficient on its one-dimensional line. For \(d>2\) vary the linear and next-to-leading coefficients by \(z,a\bar z\) for \(z\in\mathbb F_{q^2}\). The two functions \(z,z^q\) are linearly independent even over the algebraic closure, by the root bound.

Set \(L=(P-Q)/(a/P(0)-1)\). Use the transfer of UC §6 and UG (20) on the \(b\) copies with \(Z=D_0\) or \(D_0^{-1}\). The proof of (20) uses only coprimality and unequal constants, so applies to the whole \(P\). Let \(\Lambda_{P,Q}\) be the signed change of elementary divisors. It depends only on the indicated data and the direction. One eigenvalue \(z\ne1\) of \(Z\), fixed in each direction, supplies the factor
\[
                              P-(z-1)L                                  \tag{31}
\]
of degree \(d\) in the changed characteristic polynomial over the algebraic closure. It has nonzero constant \(zP(0)\) and determines \(Q\). The roots of (31) can avoid any bounded set of nonzero points by (30). The operation replaces a part of dimension \(bd\le bM\).

For a fixed destination \(Y\) with \(m(Y)\le (1+b)M\) and a fixed \(P\), only boundedly many of these changes can lead to \(Y\). All the roots of (31) occur among at most \((1+b)M\) distinct roots in \(Y\). Even allowing repetition, there are at most \(((1+b)M)^d\) choices for (31). Once it is known, multiset subtraction recovers the source. This bound applies also to destinations with repeated elementary divisors of arbitrarily high multiplicity.

For a linear polynomial \(K=t-u\), use the single change \(\Lambda_K\) replacing \(b\) copies of \(u\) by \(uZ\). It too is injective on its domain. No relative scalar quotient is taken during any of these changes. The two lists already carry the exact weights for projection.

## 2. Simultaneous coverage of the low labels

Use only edges from a low endpoint obtained by the changes of §1, in either direction. We show the weighted Hall inequality for **any** set \(S\) of low labels on one side, with all its neighbors on the other side allowed. This is a bipartite argument and does not require reality of the target.

Send \(w(X)\rho_P(X)\) from \(X\in S\) for each \(P\), where \(\rho\) is as in UU (25), using the fixed \(M\) here. For \(d\ge2\) divide this amount equally among the choices (30). For \(d=1\) send it along the single change. Denote receipts by \(U(Y)\). The stability estimates of UU §2 apply since each change edits boundedly many elementary divisors. All marks contributing to \(Y\) still occur there in runs of length \(\ge n/(4M^2)-O(1)\). There are at most \(M\) such marks, with at most one linear mark by divisibility. For fixed \(P\) of degree at least two, §1 and the bound \(w(X)\le M\) give a receipt at most
\[
                         (C/q)\big(\rho_P(Y)+O(1/n)\big) .             \tag{32}
\]
A contributing linear mark gives weight one at both ends and receipt at most \(\rho_K(Y)+O(1/n)\). Thus \(U(Y)\le w(Y)+O(1/n)\). For an overload \(U(Y)>w(Y)\) we need both a linear contributor and at least one contributor of degree at least two. Also \(\rho_K(Y)\ge 3/4\) for all sufficiently large \(n,q\), by (32).

Fix such an overloaded \(Y\), take its unique linear contributor \(X=Y-\Lambda_K\in S\), and let \(P\) be one of its contributing nonlinear marks. Here and below “nonlinear” for a polynomial means degree at least two. The long run of \(P\) survives at \(X\). For each ordered pair \(K,P\) fix in advance \(M+1\) choices \(Q_1,\ldots,Q_{M+1}\) of §1 for which (31) has pairwise disjoint root sets, all disjoint from the roots of \(P\) and of the added part of \(\Lambda_K\). This is possible by (30), successively avoiding boundedly many points, uniformly since \(q\to\infty\).

Starting at \(X\), apply \(+\Lambda_{P,Q_i}\) to the current source in step \(i\), giving a neighbor \(Y_i\). Test whether \(Y_i-\Lambda_K\) belongs to \(S\), taking it as the new source if so. The long runs survive all these steps. Each successful pair leaves behind the roots of (31) for this step, since neither operation deletes any of those roots, nor do later steps. After \(M+1\) successes the minimal degree would exceed \(M\). At the first failure, \(Y_*=Y_i\) has no linear contribution from \(K\). There is still a long run of \(K\), which precludes any other linear polynomial in the chain. By (32) the unused capacity there is at least \(1/2\) for large \(q,n\), also if no mass arrived. Only boundedly many overloads can charge the same \(Y_*\). Indeed \(K,P\) still occur among its at most \(M\) different factors of degrees at most \(M\). These choices and the stopping index determine all changes, and hence the original \(Y\). This is the bounded-fiber argument of UU §4. The \(O(1/n)\) overloads are paid for by this constant unused capacity. Summing proves Hall's inequality.

Apply Hall to the graphs of integer copies of the labels, once from each side. A set of copies has all copies of each neighbor, so the weighted test suffices. There is a single matching covering all low copies on **both** sides. To see this, take the union of the two matchings, which we may restrict to edges incident with their respective low sources. On each alternating path choose a color covering its required endpoints. For even length both endpoints are on one side and only the endpoint covered by that side's matching can be required. For odd length both endpoint edges have the same color. Cycles and common edges are immediate. This also proves that all used high copies are joined to low ones by one change of §1.

**How many high copies have been used at a node?** Fix the entire tail after the first factor, the first degree \(j\) being determined by \(n\). Every used high label has \(j\le (1+b)M\). At that node there are at most \(O_{M,r}(q^{M-1})\) used high copies, independent of \(n\). To check this, write a used destination as the multiset sum of its top and fixed tail. From the tail delete the elementary divisors belonging to the newly inserted part, in any consistent decomposition. Only boundedly many choices are possible. The tail has minimal degree at most \((1+b)M\), hence at most that many distinct token types (sum the maximal exponents), and at most \(bM\) dimensions are deleted. What remains of the tail is a submultiset of the old source. The rest of the source has bounded dimension \(j+O(bM)\), prescribed determinant and minimal degree at most \(M\). For each list of invariant-factor degrees, the positive-degree successive quotients have total degree \(\le M\). Fix all but one of their constants. The remaining constant has a specified power, with positive exponent at most the bounded dimension, hence boundedly many values. Pairing the other polynomial coefficients gives \(O_{M,r}(q^{M-1})\) choices, including the empty case. Each old source has weight at most \(M\), proving the bound by counting matched copies. This is a count of sources, so it incurs no factor for the number of changes available from one source.

## 3. Coprimality with a prescribed constant, uniformly in the degree

For any self-dual polynomial \(P\) set
\[
 \sigma(P)=\sum_{p\mid P} x_p,\qquad x_p=q^{-\deg p},\qquad
 B(P)=\prod_{p\mid P}(1-x_p),\qquad \delta=q^{-1/3}.
\]
Use distinct unitary primes. Call \(P\) typical if \(\sigma(P)\le\delta\). In particular \(B(P)\ge e^{-2\sigma(P)}\). Sample \(Q\) uniformly among monic self-dual polynomials of degree \(l\) of any fixed determinant in \(\Omega\). We will use, uniformly for all \(l\ge2\), all determinants and all \(P\) of degree \(l\),
\[
 \begin{split}
 \Pr((Q,P)=1,\ \sigma(Q)\le\delta)&\ge (1-o(1)) B(P),\\
 \mathbb E e^{C\sigma(Q)}&=1+O_C(1/q)\quad(C>0\text{ fixed}).       \tag{33}
 \end{split}
\]
The moment estimate holds also for \(l=1\).

For a fixed product of primes of total degree \(a<l\), divisibility has probability **exactly** \(q^{-a}\), by counting the quotient at its prescribed determinant. For \(a=l\) the probability is at most \(q^{1-l}\). For \(a>l\) it vanishes. Inclusion-exclusion over \(p\mid P\) therefore gives \(B(P)+O(q(2/q)^l)\) for the coprimality probability. Indeed there are at most \(2^l\) subsets. For a prime \(p\nmid P\) of degree at most \(l\), the same calculation including divisibility by \(p\) gives
\[
       \Pr(p\mid Q,\ (Q,P)=1)=x_p B(P)+O(q(2/q)^l).
\]
Here terms whose prescribed divisors have degree greater than \(l\) have idealized value at most \(q^{-l}\) and actual value zero. Since
\(\sum_{\deg p\le l} x_p=O(1+\log l)\) and \(\sum_p x_p^2=O(1/q)\) by UC (2), summing after weighting by \(x_p\) gives
\[
 \mathbb E[\sigma(Q)\mathbf1_{(Q,P)=1}]=O(B(P)/q).
\]
Indeed \(B(P)\ge(1-1/q)^l\), and \(q(2/(q-1))^l(1+\log l)=O(1/q)\) uniformly for \(l\ge2\) as \(q\to\infty\). Markov's inequality proves the first estimate of (33).

For the second, expand \(\prod_{p\mid Q}(1+(e^{Cx_p}-1))\) using \(0\le e^{Cx_p}-1\le C' x_p\) for a constant \(C'\ge1\). The terms below degree \(l\) cost at most \(\prod_p(1+C'x_p^2)=1+O_C(1/q)\). For degree \(l\) at most \(2q^l\) different squarefree polynomials occur. Their total contribution is at most \(2q(C'/q)^l=O_C(1/q)\) for \(l\ge2\). For \(l=1\) use \(\sigma(Q)=1/q\).

One further consequence concerns the weights. Fix a node with top \(P=A V\), where \(A\) is the next polynomial or 1, and let \(s=\deg V>0\). As \(V\) ranges over its determinant slice,
\[
  q^{1-s}\sum_V w(A V,\text{tail}) e^{2\sigma(V)}=1+o(1) .           \tag{34}
\]
In fact \(he\mid s\) in UG §5 by subtraction of degrees. If \(w>1\), the quotient \(V\) too must be a proper power or invariant by nontrivial scaling, because the same condition with the same exponent or scaling holds for both \(P\) and \(A\). There are at most \(4s q^{\lfloor s/2\rfloor}\) such polynomials even without a determinant condition. At \(s=1\) there are none. At \(s=2\) there are only boundedly many at fixed determinant. The square case has at most two choices of the constant of the linear root, and the scaling case forces the linear coefficient to vanish. For \(s\ge3\) the excess in (34) is at most \(4s^2 e^{2s/q}q^{1-\lceil s/2\rceil}=o(1)\) uniformly, by a geometric bound on each parity. Now apply (33) to the ordinary part of the sum.

## 4. Sending every high noncyclic label to its parent

Use the tree of UG §6 where a node fixes the tail after the top, its parent dropping the first member of the tail. A high child has labels
\[
             (P,A,T),\qquad A\mid P,\quad \deg P=l>M,\quad
                       \deg A=d,\quad 1\le d\le l .
\]
Here \(T\) is a possibly empty list. From each such label use opposite parent labels \((A Q,T)\), where \(Q\) has degree \(l\), the prescribed determinant, is coprime to \(P\), and is typical. In fact \(Q\) is then coprime to \(A\) as well. For \(r=1\), UC §6 changes the top \(P\) to \(Q\) by a homology of the required determinant, which specifies its full class. For \(r\ge2\) use UC (1) with \(D_0\) or its inverse padded to dimension \(l\), having support \(r\) there. The other factors stay fixed and \(A,Q\) combine to the cyclic factor \(A Q\). These are edges in the lists.

Exclude any parent label with even one copy already used by §2. At each parent there were at most \(O_{M,r}(q^{M-1})\) of these, and none if \(l+d>(1+b)M\). It follows from (33) that at least
\[
                           \tfrac12 q^{l-1}e^{-2\sigma(P)}             \tag{35}
\]
choices remain for sufficiently large \(q\), uniformly. In the range with exclusions, \(l\) is bounded and \(l>M\), so \(B(P)=1-o(1)\) and the exclusions cost only \(O(1/q)\) in relative terms.

Send the entire remaining weight at each child label uniformly over its choices. We prove the total receipt at **any** fixed parent label is \(o(1)\) even if every child sent its full original weight. Fix this parent \((F,T)\). A candidate \(A\mid F\) fixes \(Q=F/A\) and the child node. For \(d<l\), writing \(P=A V\) and \(s=l-d\), the receipt from that child node is at most
\[
    2q^{1-l} e^{2\sigma(A)}\sum_V w(A V,A,T)e^{2\sigma(V)}
                           \le 4q^{-d} e^{2\sigma(A)}                 \tag{36}
\]
by (34). For \(d=l\), \(P=A\), with weight at most \(d\). There are at most \(2^{2d}\) monic divisors of \(F\) in this case. Thus the sum for \(d=l\) is at most \(2^{2d+1}d q^{1-d}e^{2d/q}=o(1)\) uniformly for \(d=l>M\).

To sum (36), put \(t=\sigma(F)\). If \(t\le2\delta\), even summing over all nonconstant divisors gives
\[
          \sum_{1\ne A\mid F} q^{-\deg A}e^{2\sigma(A)}
                 \le e^{2t}\big(e^{2t}-1\big)=o(1)
\]
by the geometric series at each prime. If \(t>2\delta\), every eligible \(A\) must have \(\sigma(A)\ge t-\delta\), since \(Q\) is typical. Hence the same sum restricted to eligible divisors is at most
\[
 e^{-q(t-\delta)}
      \prod_{p\mid F}\left(1+\frac{x_p e^{(q+2)x_p}}{1-x_p}\right)
    \le \exp\big(-q(t-\delta)+2e^2t\big)=o(1).                       \tag{37}
\]
Here \(x_p\le1/q\) and \(q\delta\to\infty\). This restriction prevents accumulation at a parent containing very many different small primes. In particular the estimate has no implicit assumption on the size of \(\log n\) relative to \(q\).

Process the high nodes in increasing top degree, subtracting receipts before distributing what remains. All parent labels were either excluded completely or had their full initial weight before child requests. The receipt bound and \(w\ge1\) ensure feasibility. All nonroot labels have now been filled on both sides. The root has no fixed tail, and for \(n>(1+b)M\) it suffered no losses from §2.

## 5. Matching the cyclic labels at the root

At the root both sides have \(q^{n-1}\) labels. The remaining total weights are equal, since multiplication by \(c\) initially identified the two lists with their weights, and each assignment used equal amounts. Each root label retained at least \(1-o(1)\) weight by §4. For every \(P\) all coprime opposite labels are available by the same cyclic argument. By (33) and (34), on each side
\[
             q^{1-n}\sum_{\sigma(P)>\delta}w(P)e^{2\sigma(P)}=o(1).
\]
Indeed the unweighted part follows from the second moment estimate with \(C=2\) in (33) by subtracting 1 and using \(e^{2\delta}-1\ge2\delta\) on the exceptional set to bound its relative size. The excess weight was bounded separately in (34).

Distribute each atypical label's remaining mass uniformly to the typical coprime labels on the opposite side. By (33) and the last display the additional receipt at each label is \(o(1)\), in both directions. Typical labels now have weight at least \(1-o(1)\) and each has at least \((1-o(1))q^{n-1}\) typical neighbors by (33). The remaining total on either side is at most \((1+o(1))q^{n-1}\). Thus every label sees more than half the remaining mass on the opposite side. This gives weighted Hall. A nonempty set of weight at most half has enough neighbors already from one member, and a set of weight more than half meets the neighborhood of every opposite vertex. All weights used in the construction are rational, so one can clear denominators to apply ordinary Hall.

This finishes the transport and proves the claimed uniform large-field result. The use of \(q\to\infty\) is essential to the estimates here, in particular (30), (32) and (37). This argument supplies no list of exceptional field sizes.

**Dependencies and scope.** The supporting assertions UC, UG, UU and the fixed-dimension argument are paper proofs with their stated external inputs. The calculation in (33) and the use of typical polynomials in (36)–(37) specifically address the loss of cyclic products at support one. None of the arguments assumes that general pairs of cyclic unitary classes realize every homology.


## 6. An effective subcase, projective homologies for \(q\ge65536\)

For this particular target one can **drop the unknown thresholds**. For \(n\ge3,\ q\ge2^{16}\), every target with a lift \(cD\) where \(D\sim{\rm diag}(\beta,1,\ldots,1),\ \beta=c^{-n}\ne1\), satisfies the original inequality. By the earlier [transvection argument](unitary_transvection.md) this also completes support one in those fields. We give loose explicit estimates to separate this result from the asymptotic character bounds.

Use §§3–5 directly with **all** nodes of the tree, no low-label stage. Only the constructive UC §6 and the elementary label and weight facts in UG are needed. The one case with \(l=1\) has \(d=1\) and all factors equal to the same linear polynomial \(A\). This label has weight one. Use the unique linear \(Q\) of the prescribed determinant. It differs from \(A\) since \(\beta\ne1\). Its parent \((A Q,T)\) has at least one tail member since \(n\ge3\). The tail forces \(A\), so this parent cannot receive from another child. All other receipts have \(l\ge2\), including those at the root. A parent of degree two is never asked to accept an additional receipt with \(l\ge2\).

Put \(\delta=1/128\) for this section. The following bounds justify the construction for every \(q\ge65536\).

* The prime sums used in §3 satisfy \(\sum_p x_p^2\le1/(q-1)+1/(q^2-1)\le2/q\) and \(\sum_{\deg p\le l} x_p\le2l\). The absolute error in either inclusion-exclusion probability is at most \(q(2/q)^l\), because each individual error is at most \(q^{1-l}\). Dividing by \(B(P)\), the error is at most \(q(2/(q-1))^l\le5/q\), and after multiplication by \(2l\) it is at most \(20/q\). Both bounds start at \(l=2\) and decrease. The \(\sigma\)-weighted coprimality expectation is therefore at most \(22B(P)/q\). After restricting to typical outputs the coprime probability is at least \((1-2821/q)B(P)\ge(19/20)B(P)\). In particular it is at least \(9/10\) for typical \(P\), using \(B(P)\ge1-\sigma(P)\).
* In (33) with \(C=2\) one can take \(C'=4\), using \(e^u\le1/(1-u)\) for \(0\le u<1\). Thus the unweighted moment on a determinant slice is at most \(e^{8/q}+2q(4/q)^l\le1+48/q\) for \(l\ge2\). For \(l=1\) this bound follows directly. The contribution of the excess weights in (34) is at most \(128/q\). At \(s=2\) it is at most \(3 e^{4/q}/q\). At \(s\ge3\) the bound \(4s^2e^{2s/q}q^{1-\lceil s/2\rceil}\) starts at at most \(128/q\) for \(s=3,4\), with ratio at most \((5/3)^2 e^{4/q}/q<1\) in steps of two. In particular (34) is at most \(1+176/q\).
* Hence (35) and (36) hold with the displayed constants for every \(l\ge2\). For \(t\le2\delta\), the bound for the sum in (36) including its factor 4 is at most \(4(32/31)(1/31)=128/961\). For \(t>2\delta\), (37) including the factor 4 costs at most \(4\exp(-(q-32)\delta)<1/100\), using \(2e^2<16\). The equal-degree contribution \(2^{2d+1}d q^{1-d} e^{2d/q}\) for \(d\ge2\) starts at most \(128/q\), with ratio at most \(6e^{2/q}/q<1\). Thus total receipts at each parent with top degree at least three are below \(1/6\). Sending only residual masses is feasible, including from top degree two.
* At the root the unweighted atypical contribution with factor \(e^{2\sigma}\), divided by \(q^{n-1}\), is at most \(65\cdot48/q\), since \(e^{2\delta}-1\ge1/64\). Including the excess weights gives at most \(3248/q\). The distribution to typical labels adds at most \(6496/q<1/10\) at any one. Each typical label retains more than \(7/10\) and sees at least \((9/10)q^{n-1}\) typical neighbors. Their weight exceeds half the remaining total, which is at most \((1+176/q)q^{n-1}\) before halving. Section 5 finishes the proof.

This value of \(65536\) applies only to the support-one assertion. It is not a proposed value of \(Q_*\) for all targets.

