# An effective bound for the two Olson questions

This is a paper argument with a finite exact calculation. The partial formalization uses a separate numerical argument. All terminating decimals are exact rationals. Instructions for checking the calculation and the scope of the Lean lemmas are in [solution.md](solution.md).

## Result and dependencies

Write $T_j=j(j+1)/2$. For a set $A$ let $S(A)$ be the set of all subset sums, **including the empty sum**, and $M(A)=|S(A)|$. Say $A$ is free if only the empty subset sums to zero. We obtain the following two bounds for a free $m$-set in a finite abelian group of order $n$, for $m\ge96$.

1. $M(A)\ge \lfloor m^2/2\rfloor+2$.
2. For odd $n$, either $n\ge T_m-1$, or $m=5s+2$, $s\ge1$, $n=25T_s=T_m-3$ and the group is cyclic.

For even $n$, the first bound gives $m^2<2n$. These alternatives put every such $m$ in the predicate `CoveredSize` of [Reduction.lean](Reduction.lean). For sizes at most 95 use $T_{95}=4560$ when $n\ge4559$, and $95^2<2\cdot4558$ at the even order 4558. Thus the two conclusions in the question follow **for every $n\ge4558$**. The comparison at the exceptional orders uses the explicit five-lift construction in [solution.md](solution.md).

The proof uses the deletion and restoration strategy in Liu [L, Appendix A], and the analysis of dense cosets and extremal kernels in Han, Liu and Zhong [HLZ, Sections 5–6]. We supply our own numerical argument. We do not assume either the reported calculation for $m\ge185$ in [L] or an effective value of the unspecified cutoff in [HLZ]. We use finite character orthogonality and Kneser's addition theorem [K]. Section 5 proves the restricted sumset bounds we need from [GGH]. The small-group input needed here stops at order **128**. The longer search in `orders.jsonl` is separate.

Here is the organization.

* Sections 1–2 give a first support bound, valid in every group. The smaller of a support and its complement controls the loss when an element is removed.
* Section 3 shows that small loss forces the remaining set into a short progression of cosets of a subgroup. The numerical parameters in this implication have short rational witnesses.
* Sections 4–6 turn such a progression into an interval with two representations per point. Restoring the deleted terms and analyzing the ends of the interval gives a contradiction or the stated exception.
* Section 7 explains the finite calculation up to set size 999. Section 8 continues the induction for all larger sizes. The details of the finite tests are included so that the computation can be reproduced without any of the exploratory runs.

## 1. Deletions

### Supports and involutions

We may work in $F=\langle A\rangle$. Write $N=|F|$. For the odd-order assertion we will explicitly exclude a proper generated subgroup before using $N=n$. During deletion let $C$ be the remaining set, $c=|C|$. Maintain $\langle C\rangle=F$ or stop.

In a free set, zero and the total sum have unique representations, by definition and complementation. The involutions in a free set are independent over $\mathbb F_2$, since a dependence gives a nonempty zero sum. If there are $i$ of them, their subset sums form a subgroup $K$ of order $d=2^i$. The other terms project to a free **sequence** modulo $K$. Indeed, a nonempty sum in $K$ could be canceled by a subset of the involutions. The partial sums of a free sequence, including zero, are distinct in any ordering. Each projected sum has all $d$ lifts. In particular
\[
 M(A)\ge 2^i(m-i+1).                                                     \tag{1}
\]
This also proves that a free set in a group of order $h$ has size at most $\lfloor h/2\rfloor$. If it has an involution, project modulo that single involution and use partial sums. Otherwise use inverse pairs, since a free set contains no two distinct opposites.

We use two versions of the process. In the ordinary one take $K=\{0\}$, $d=1$, and allow every term to be deleted. In the other protect the $i$ involutions of $A$ and use the subgroup $K$ above throughout. When there are at least two unprotected positions, set
\[
 X=S(C)\setminus\bigl(K\cup(\sigma(C)+K)\bigr),\qquad
 b=\min(|X|,N-|X|),\qquad D=\{0\}\cup C\cup(-C).
\]
Here $\sigma(C)$ is the total sum. The two removed cosets are distinct by projected freeness, so $|X|=M(C)-2d$. Each point of $X$ comes from a nonempty proper subset of the unprotected positions, with arbitrary kernel correction. This holds also for the ordinary version.

Let $\Delta$ be the maximum loss $M(C)-M(C\setminus\{x\})$ over unprotected $x$, and choose a maximizing $x$. This loss is a positive multiple of $d$. Indeed the two supports are unions of $K$-cosets, and a zero loss would make the smaller support invariant under $x$, hence contain $-x$, contradicting freeness.

For a set $U\subseteq F$, write $\lambda_U(y)=|(U+y)\setminus U|$. This equals half the size of the symmetric difference, so it is even in $y$, subadditive, and unchanged by taking the complement of $U$. We have
\[
 \lambda_X(y)\le\Delta\qquad(y\in D).                                      \tag{2}
\]
In fact, deleting any unprotected term $y$, the analogous proper support of $C\setminus\{y\}$ and its translate by $y$ both lie in $X$. Their common size is $M(C\setminus\{y\})-2d$ even with just one unprotected term left. Hence $X\cap(X+y)$ has at least that size. Protected terms preserve $X$. For indexed weights, the ordinary form is `Support.deletion_loss` in [Deletion.lean](Deletion.lean). One can apply it in $F/K$ and multiply by $d$.

If deleting $x$ causes failure of generation, then $x$ lies outside the subgroup generated by what remains. The two translates of the smaller support are disjoint, giving
\[
 M(C)=2M(C\setminus\{x\}).                                                \tag{3}
\]
In every application we account for this possibility. [Protect.lean](Protect.lean) proves (1), the gain of at least $2^i$ when an unprotected term is added, and (3). [Ambient.lean](Ambient.lean) proves the capacity bound by half the group order and the reduction to the generated group.

### Word lengths

Let $x_0\le |D|$, and suppose $a(t)$ is a nondecreasing upper bound for the size of a free set in a group of order $t$, with $a(0)=0$. We use
\[
 x_0=2c+1-\min(c,I),\qquad
 v=\max\left(\lceil2x_0/3\rceil,\ x_0-1-2a(c-1)\right),                    \tag{4}
\]
where $I$ bounds the number of involutions of $C$. For $c\ge2$ we have $2\le v<x_0\le3v/2$. With repetitions allowed, for $r\ge1$,
\[
 |rD|\ge\min\{N,x_0+(r-1)v\}.                                             \tag{5}
\]
Here is a self-contained proof of (5) by the atom method. If
$D=F$ there is nothing to show. Otherwise among nonempty $B$ with
$B+D\ne F$ minimize $|B+D|-|B|=\kappa$, and call a minimizer
of least cardinality an atom. Singletons are admissible, so atoms
exist. They are preserved by translation.

Let $P$ be an atom, $h=|P|$. Its exterior $Q=F\setminus(P+D)$
is nonempty and $Q+D$ misses $P$ by symmetry of $D$. Hence
$|Q+D|-|Q|\le\kappa$ and $|Q|\ge h$. In particular $2h+\kappa\le N$.
If two atoms $P,P'$ meet, $(P\cap P')+D$ has at least
$|P\cap P'|+\kappa$ points. Consequently
\[
 |(P\cup P')+D|\le 2h+\kappa-|P\cap P'|<N.
\]
Minimality applies to the union too. By inclusion-exclusion, the
expansion of the intersection is exactly $\kappa$, so the intersection
has size at least $h$ and $P=P'$. Translate an atom $H$ to contain
zero. For each $x\in H$, the atom $H+x$ meets $H$ at $x$, so
$H+x=H$. Thus $H$ is a subgroup.

The set $D+H$ meets at least three cosets. Its image in $F/H$ is
symmetric, contains zero and generates. With one or two elements it
would itself be a subgroup, forcing $D+H=F$. Therefore
$\kappa=|H+D|-h\ge2|D|/3$ and $\kappa\ge2h$. If $h<c$, then
$|D\cap H|\le 1+2a(c-1)$, so
$\kappa\ge |D\setminus H|\ge x_0-1-2a(c-1)$. For $h\ge c$ the
bound $2h$ suffices. Thus every step after the first expands by at
least $v$ until the sumset fills $F$, proving (5). See
[Atom.lean](Atom.lean), [Cosets.lean](Cosets.lean) and
`Growth.signed_balls` in [Directions.lean](Directions.lean).

Let $Z$ be the smaller side of $X$. For any set of nonzero directions $E$,
\[
 \sum_{y\in E}\lambda_Z(y)\ge |E|b-b(b-1)
\]
by counting ordered unequal pairs of $Z$. Take the $2b-1$ nonzero directions of smallest word length in $D$. They exist since $2b\le N$ and $D$ generates $F$. Their total length is $\sum_{r\ge0}(2b-|rD|)_+$ with $0D=\{0\}$. Applying (2) and (5) gives
\[
 b^2\le \Delta Q(b),\qquad
 Q(b)=2b-1+\sum_{r\ge0}(2b-x_0-rv)_+.                                    \tag{6}
\]
Here and below $z_+=\max(z,0)$. See `Support.total_overlap` and `Support.boundary_words` for the counting inequalities.

For just a lower bound $b\ge b_0\ge2$, use the following rule. Put
\[
 j=\max(0,\lceil(2b_0-x_0)/v\rceil),\qquad C_j=1+jx_0+v j(j-1)/2 .
\]
On the piece with $j$ positive terms in the sum, $b^2/Q(b)=b^2/(2(j+1)b-C_j)$. Its minimum on the positive-denominator domain is $C_j/(j+1)^2$, at $b=C_j/(j+1)$. These minima are nondecreasing in $j$, as they equal
\[
 v/2+(x_0-3v/2)/(j+1)+(1-x_0+v)/(j+1)^2 .
\]
On the current piece take the value at $\max(b_0,C_j/(j+1))$. Take the **lesser** of this bound and the next piece's minimum $C_{j+1}/(j+2)^2$, then round up.

When $2b_0\le x_0$, use also the ceiling of
\[
 \min\left(\frac{x_0+1}{4},\ b_0-\frac{b_0(b_0-1)}{x_0-1}\right).
\]
For $b\le x_0/2$ use the increasing average over $x_0-1$ single directions. For larger $b$ use the minimum for $j=1$. The maximum of the applicable rounded bounds is `step` in [growth.py](growth.py). [Word.lean](Word.lean) proves (6) from (5) by summation by parts, stopping at $2b$ points. [Step.lean](Step.lean) proves the two rounded lower bounds for any $b\ge b_0$. `Growth.guaranteed_deletion` in [OneStep.lean](OneStep.lean) combines the entire ordinary one-step estimate, assuming only the capacity, involution and smaller-side bounds for a generating free set.

In the checks giving (6) the smaller side has size at least two. For ordinary deletion this follows from the four sums of any two terms. For protected deletion the two endpoint cosets already have size $2d$ and at least one more coset occurs, with $d\ge2$ in the nontrivial case.

We record two simpler consequences. Whenever (5) holds with $2rD_0$ in place of $x_0+(r-1)v$, for real $D_0>0$,
\[
 \Delta\ge\tfrac12\min(b,D_0),\qquad
 \Delta\ge D_0-D_0^2/b .                                                   \tag{7}
\]
Indeed one can replace $Q$ by $\sum_{r\ge0}(2b-2rD_0)_+$. The ratio of $b^2$ to this sum is continuous and nondecreasing, by differentiation on the pieces $\lfloor b/D_0\rfloor=j$, where the derivative has the sign of $b-jD_0$. It equals $b/2$ up to $b=D_0$. The sum is at most $b^2/D_0+b+D_0/4$, which gives the other bound using $(1-t)(1+t+t^2/4)\le1$ for $t\ge0$.

## 2. Initial support bounds

For groups of order $1\le h\le128$ the small calculation gives the following inclusive support bound for every nonempty free $j$-set.
\[
 M\ge L_j=\lfloor j^2/2\rfloor+
 \begin{cases}1&j=4,7,\\2&\text{otherwise.}\end{cases}                    \tag{8}
\]
Take $L_0=1$. Orders through five follow from the size bound and the four distinct sums of a free pair. For every type of order $6\le h\le128$, `kernels` in [replay.py](replay.py) runs the simultaneous exclusion of [solution.md](solution.md), including types for which the main search uses the prime-power shortcut. It checks all intermediate entries $f(j)=L_j-1$ below $j_0=\lfloor\sqrt{2h-1}\rfloor+1$ and excludes $j_0$ by setting $f(j_0)=h$. Larger free sets would contain one of size $j_0$.

For ordinary deletion compute unconditional lower bounds $Y_j$ for $M$ through 1000, starting with $Y_0=1,Y_1=2,Y_2=4$. Use
\[
 a(h)=\max\{0\le j\le h/2:Y_j\le h,\ \ h>128\ \text{or}\ L_j\le h\}.
\]
Only smaller indices are needed in (4), and $a$ is nondecreasing. For a free $m$-set assume $M\le T_m$, as the result will be capped at $T_m+1$. Take the largest $I\le m$ satisfying (1) with $T_m$ as budget. Start with $u=0$, a guaranteed cumulative loss. At each $c=m,\ldots,2$ record $u+2Y_{c-1}$ for possible failure in (3). Then increase $u$ by `step` with
\[
 b_0=2\quad(c=m),\qquad b_0=\min(u+2,Y_c-2)\quad(c<m).
\]
Indeed $N\ge M(A)$ and $M(C)\le M(A)-u$. At the first step use $M(A)\ge4$. Take the minimum of all recorded numbers, $T_m+1$ and the final $u+2$. Maximize this with $Y_{m-1}+1$, since every deletion loses at least one. This defines $Y_m$.

`Growth.schedule_profile` in [Schedule.lean](Schedule.lean) proves the induction for every finite limit. Its two main inputs are (8) and numerical schedules satisfying the displayed bounds, including the tests for capacity and rounding. It does not assume that the sequence of deleted sets continues to generate. The finite verification of these inputs is external to Lean.

[growth.py](growth.py), [audit_growth.cpp](audit_growth.cpp) and [audit_threshold.py](audit_threshold.py) agree on all entries. The checks used later are
\[
 Y_j-1\ge j^2/5\quad(0\le j\le1000),\qquad
 4Y_j>j(j+1)\quad(96\le j\le1000).                                        \tag{9}
\]
In particular in the odd-order problem with $96\le m\le1000$ and $n\le T_m-2$, the set generates the group. Otherwise $n\ge2Y_m>T_m$. For larger $m$ we will use induction on $m$. In the support problem we always work in the generated group, allowing arbitrary $N$.


## 3. A short progression of cosets

Fix a step with $C$ generating $F$. Suppose $\Delta\le\lambda c$, where
\[
 0<\eta\le\lambda<\gamma,\quad |D|\ge2\beta c,\quad v\ge2\eta c.
\]
Set $\xi=b/N$ and $\epsilon=\lambda c/b$. Thus $0<\xi\le1/2$. Below we give sufficient rational tests which imply that there is a surjection $F\to\mathbb Z/q\mathbb Z$ with kernel $H$ of size $h$, under which all terms of $C$ have absolute least residue at most $L$, with
\[
 1\le L<q/2,\qquad Lh<\gamma c.                                           \tag{10}
\]

### Moments of the intersection function

Let $f=1_Z$ and $\rho(y)=|Z\cap(Z+y)|/N$. Use normalized Fourier coefficients $\widehat f(\chi)=N^{-1}\sum_z f(z)\overline{\chi(z)}$. Write
\[
 a_*=\max_{\chi\ne1}|\widehat f(\chi)|/\xi,\qquad
 V(s)=|\{y:\rho(y)\ge(1-s)\xi\}|\quad(0\le s\le1).
\]
The level set contains $\lfloor s/\epsilon\rfloor D$ by (2), so $V(s)\ge 2\eta c\lfloor s/\epsilon\rfloor$ by (5). Indeed $2\eta c/\epsilon\le2b\le N$.

Uniform averaging on $F$ and integration of level sets give, for $0<z\le1$,
\[
 \xi^2=\mathbb E\rho=\frac{\xi}{N}\int_0^1 V(s)\,ds,\qquad
 \mathbb E(\rho-(1-z)\xi)_+^2=\frac{2\xi^2}{N}\int_0^z(z-s)V(s)\,ds .          \tag{11}
\]
By character orthogonality $\mathbb E\rho^2=\sum_\chi|\widehat f(\chi)|^4$. The trivial coefficient equals $\xi$ and the sum of squared moduli equals $\xi$. Thus $\operatorname{Var}\rho\le a_*^2\xi^3(1-\xi)$. [Autocorrelation.lean](Autocorrelation.lean) proves these moment identities using sums in place of averages. Its variance bound uses $\rho/\xi$ as the random variable, so its variance is divided by $\xi^2$. Conjugating a coefficient does not change its modulus. The square of the positive part is at most the full square. Consequently, if the second quantity in (11) is at least $P_0\xi^3$, then $a_*\ge a$ whenever
\[
 \xi\bigl(P_0-a^2(1-\xi)\bigr)\ge(z-1+\xi)^2,\qquad 0<a\le1.                 \tag{12}
\]
The difference of the two sides is concave in $\xi$, so endpoint checks suffice, even at the limiting left endpoint zero.

The integral of the fractional part $\{s/\epsilon\}$ from $0$ to $v'$ is at most $v'/2$, by splitting into full periods and a final partial period. Integrating again yields a weighted cost at most $z^2/4$ for weight $z-s$ up to $z$. For $\epsilon\le e_0$ our first choice for (12) is therefore
\[
 P_0=\frac{2\eta}{3\lambda}\left(z^3-\frac32 e_0 z^2\right).                 \tag{13}
\]

### Integer lifts

Take a maximizing character with image of order $q_0>1$, using $\exp(2\pi i/q_0)$ as generator. Let $t_y$ be the signed least residue for $y\in D$. Subtracting the Fourier coefficient of a translate of $f$, whose difference from $f$ has absolute sum $2\lambda_Z(y)$, gives
\[
 a_*|\sin(\pi t_y/q_0)|\le\epsilon .
\]
See `sine_bound` in [Spectrum.lean](Spectrum.lean) for the differencing argument. If $a_*\ge a$ and $e_0\le0.26a$, the angle $\theta=\pi |t_y|/q_0$ is below $0.27$ since $\sin(0.27)\ge0.27-0.27^3/6>0.26$. From $\sin\theta\ge\theta-\theta^3/6$ and $\pi>3.14$ we obtain $|t_y|/q_0<\epsilon/(3.1a)$. There is no ambiguity at the half-period. See [Sine.lean](Sine.lean) for the small-angle estimate and for a seventh-degree estimate used in the fixed-order tests.

Divide all heights $t_y$ by their positive gcd $d_1$. It is positive since $D$ generates $F$. Let $E$ be the resulting set of pairs $(y,t_y/d_1)$ in $F\times\mathbb Z$, and $\Gamma=\langle E\rangle$. Both coordinate projections are onto. Put
\[
 H=\{y:(y,0)\in\Gamma\},\quad h=|H|,\quad L=\max_{(y,j)\in E}|j|.
\]
There is a least positive $q$ with $(0,q)\in\Gamma$ by finiteness of $F$. Heights over a given point agree modulo $q$, so they give a surjection from $F$ onto $\mathbb Z/q\mathbb Z$ with kernel $H$. We have $N=hq$ and $q_0\mid d_1 q$. Thus $L/q<\epsilon/(3.1a)$, giving $L<q/2$. In particular the projection $rE\to rD$ is injective if
\[
 r\epsilon\le1.55a,                                                      \tag{14}
\]
because $2rL<q$. Later improvements of $a$ use the same character and lifts.

[Phase.lean](Phase.lean), [Pairs.lean](Pairs.lean) and [Normalize.lean](Normalize.lean) verify this normalization. They initially write the character using denominator $N$, which gives the same signed fraction away from the half-period. [LiftWords.lean](LiftWords.lean) verifies injectivity and the equality of the two word counts under $2rL<q$.

### Counting the lifts

Assume for contradiction $Lh\ge\gamma c$. Choose $g\in E$ of height $L$ and project by $\pi$ to $Q=\Gamma/\langle2g\rangle$. The order of $Q$ is $2Lh$ by considering heights modulo $2L$ and the $h$ choices at each height. Write $P=\pi E$ and let $T$ consist of projections with two preimages in $E$. The height range $[-L,L]$ shows that two is the maximum and double lifts differ by $2g$. In particular $T$ contains the image $\bar g$ of $g$, a nonzero involution. The set $P$ contains zero, is symmetric and generates $Q$. Put $p=|P|/c,t_0=|T|/c$. Then
\[
 p\ge\beta,\quad t_0\ge(2\beta-p)_+,\qquad
 |rE|\ge\sum_{j=0}^r |jP+(r-j)T|\quad(r\ge1).                              \tag{15}
\]
Indeed the projected sets are nested in increasing order. A point first occurring at $j$ has at least $r-j+1$ distinct lifts obtained by switching the $r-j$ double lifts one by one. This gives (15) upon summing. [LiftCount.lean](LiftCount.lean) verifies the inequality with the two lifts of each member of $T$ as input.

For clarity, the following bounds on cardinalities in $Q$ are in units of $c$, capped at $2\gamma$ whenever necessary. For a proper sumset with stabilizer $J$, any summand $P$ satisfies $|P+J|\ge3|J|$ as in (5). By Kneser, an additional copy increases the lower bound by at least $2p/3$. More precisely one can use the preceding sum as a single summand and add $P$. For $j\ge1$,
\[
 |jP|/c\ge\min(2\gamma,(2j+1)p/3).
\]
This follows from $|P|/c=p$ and the same increment. We use three lower estimates for $|P+T|/c$.

* The first is $2p/3+\max(p/3,t_0)$, by containment of a translate of $P$ and by adding $P$ to $T$.
* The second is $\min\{\max(p,4t_0),p+t_0/2,3\gamma/2\}$. To see this let $J$ stabilize a proper $P+T$ and write $u=|J|/c$. If $T$ meets at least two $J$-cosets, then $|T+J|/c\ge\max(2u,t_0)$, and Kneser gives $p+t_0/2$. Otherwise $T$ lies in a single coset. If $P$ meets at least four cosets, then $|P+T|/c\ge\max(p,4t_0)$. With three cosets, if $\bar g\in J$, then $u\ge2t_0$. Indeed $T$ has height $L$ modulo $2L$ and $T+\bar g$ has height zero, so the two are disjoint in that coset. This again suffices. If $\bar g\notin J$, the three projected points are zero and two different involutions by symmetry. They generate $Q/J$, of order four, so $3u\ge3\gamma/2$.
* Finally at least one of the following two pairs of bounds holds for $(|2T|/c,|P+T|/c)$, with $z_0=\min(\gamma,3t_0/2)$.
\[
 (t_0,3t_0)\qquad\text{or}\qquad(z_0,t_0+z_0).
\]
For $L\ge2$, some height in $E$ lies strictly between zero and $L$ by symmetry and the gcd. Thus $P$ meets at least four heights modulo $2L$ and its sum with $T$ contains four disjoint translates. For $L=1$, if $|2T|\ge\min(h,3|T|/2)$, use the disjoint $T,2T\subseteq P+T$ and $h\ge\gamma c$. Otherwise $2T$ has a stabilizer $J$ inside the height-zero group of size $h$. Kneser forces $T$ into one $J$-coset, since meeting two would give $|2T|\ge3|T|/2$. Then $|J|=|2T|<h$, so $Q/J$ has order greater than two. Its symmetric generating set from $P$ has at least three points, yielding three disjoint translates of $T$.

Here is exactly how [spectral.py](spectral.py) checks a rational loss $D_0$ for
\[
 |rE|\ge 2\gamma c(r-D_0)\qquad(r\ge1).                                   \tag{16}
\]
In each mesh cell of width $0.001$ from $\beta$ to $2\beta$, take $p$ at the **left** endpoint and $t_0=(2\beta-p_{\rm right})_+$. Include the final unbounded cell with $p=2\beta,t_0=0$. All the lower estimates are nondecreasing in both arguments. Use the largest applicable lower bound $U$ for $|P+T|/c$ capped at $2\gamma$, separately in each case of the third estimate. Let $V$ be the corresponding bound on $|2T|/c$. At $r=1$ use $p+t_0$. For $2\le r\le6$ use in (15)

* $V$ for $j=0$,
* $\min(2\gamma,U+(j-1)2p/3)$ for $1\le j<r$,
* $\min(2\gamma,\max((2r+1)p/3,U+(r-2)2p/3))$ for $j=r$.

The last bound uses $rP\supseteq (r-1)P+T$. At $r=6$ the last term has reached the cap. For $r>6$ the first six terms in (15) still contain translates of the corresponding terms at $r=6$. Each term with $j\ge6$ contains a translate of $6P$, since $T$ is nonempty. Thus each additional term contributes the full cap. These finite tests suffice for (16).

### Closing the moment argument

Given a bound $a_*\ge a$ as above, take $0<t\le\min(1,1.55a)$. By (14), (16) and monotonicity of $V(s)$,
\[
 V(s)\ge2\gamma c\left(\left\lfloor\min(s,t)/\epsilon\right\rfloor-D_0\right)
 \quad (0\le s\le1).                                                      \tag{17}
\]
If $u=(z-t)_+$, the weighted integral of $\min(s,t)$ in (11) is $(z^3-u^3)/6$. The fractional-part cost up to $\min(z,t)$ is at most $(z^2-u^2)/4$, by the preceding integral estimate with the remaining constant weight included. Beyond $t$ it costs at most $u^2/2$. Thus in (12) we may now use
\[
 P_0=\frac{2\gamma}{3\lambda}
 \left(z^3-u^3-\frac32 e_0\big((2D_0+1)z^2+u^2\big)\right).                \tag{18}
\]
Iterate as needed. For the first moment in (11), (17) costs at most $t/2+1-t$ in fractional parts. We get a contradiction once
\[
 \gamma\big(2t-t^2-(2D_0+2-t)e_0\big)>\lambda.                             \tag{19}
\]
This proves (10).

[certificate.json](certificate.json) contains the parameters used. Each row has $\gamma,\beta,\eta,\lambda,D_0$ in thousandths, then witnesses for the six successive density intervals with ends $0,0.1,0.2,0.3,0.4,0.45,0.5$. In each interval $e_0$ is in hundred-thousandths and the sequence of pairs $(a,z)$ is in thousandths and hundredths respectively. Use (13) first, then (18), and set $t=\min(1,\lfloor155a\rfloor/100)$ after each step. The final pair passes (19). The independent checker uses fractions for every step of (12)–(19).

If $b\ge b_0$ and $N\ge N_0$, the applicability test for each interval with left endpoint $l$ is
\[
 e_0\max(b_0,lN_0)\ge\lambda c ,
\]
because $b=\xi N$. This avoids any need to guess the actual density.


## 4. What the progression must supply

Orient the terms of $A$ by negating some of them so that their quotient coordinates are nonnegative absolute least residues. Call the resulting integer weights **heights**. Leave terms of $H$ unchanged. The sign change does not alter support size or existence of a uniquely represented sum, for any subfamily. Toggling the negated positions in a subset translates its sum by a constant. In particular every oriented subfamily has a uniquely represented sum. There are no collisions of terms on orienting, by freeness. At most $h$ terms occur at each height. These observations hold in nonsplit extensions as well.

In the finite tests pad $L$ from (10) up to the largest integer satisfying $hL<\gamma c$. Padding uses only an upper bound on the positive heights of $C$. It does not require the padded $L$ to be less than $q/2$. Each integer height labels a fibre, the coset of $H$ above that residue modulo $q$. The weight of a subset is the sum of its integer heights. A family **covers** an interval if at each integer height in it, every point of its fibre has at least two distinct subset representations of that weight. A covered interval of width $w$ (number of integers) can be extended by any unused term of height $v'\le w$, raising the upper endpoint by $v'$. Indeed its translate and the original interval overlap or touch. Complementation reflects coverage about half the total weight.

Let $W_s$ be the total height of the oriented family at size $s$, beginning with $C$ at size $c$ and then restoring deleted terms in reverse order. The positive heights of $N'$ positions of capacity $h$ cost at least
\[
 P_h(N')=hT_z+(z+1)r,\quad N'=hz+r,\quad 0\le r<h .
\]
Fill the least expensive slots first. If $a$ of the $s$ terms are in $H$ then
\[
 hW_s\ge hP_h(s-a)=\frac{s^2+(h-2a)s-a(h-a)+r(h-r)}2.                     \tag{20}
\]
In particular $P_h(N')\ge (N')^2/(2h)+N'/2$. The packing inequality and quadratic expansion are in [Capacity.lean](Capacity.lean).

### Restoration

Suppose $C$ covers $[B,W_c-B]$ for some positive $B$. Put $A_h=a(h)$ from Section 2 for the finite calculations. It bounds the number of kernel terms **even after restoration**. In the infinite induction use an upper bound $A_h\le h/2$ specified in Section 8. Set
\[
 \omega_h=(4B-2)h-(h-2A_h)c+A_h(h-A_h).
\]
Let $\Omega$ be a common upper bound for $\omega_h$ over the possible kernels. At any stage with coverage of $[B,W_s-B]$, the width $w_s=W_s-2B+1$ satisfies
\[
 2hw_s\ge s^2-\Omega .                                                     \tag{21}
\]
Indeed $a(h-a)$ is increasing up to $h/2$, and $h-2A_h\ge0$. A positive width must be strictly below $q$, or every element of $F$ would have at least two representations. Thus there are at least $hw_s$ sums in the support, a trivial statement if the width expression is nonpositive.

Let $B_s$ be upper bounds on the support sizes along the actual chain. If $c^2-\Omega>2B_c$, this is already a contradiction. Otherwise we can restore provided
\[
 \min_{c\le s<m}(s^2-B_{s+1})>\Omega .                                    \tag{22}
\]
This ensures positive width at each step. A restored term has height $v'\le q/2$. If $v'>w_s$, the interval and its translate are disjoint modulo $q$, giving at least $2hw_s>B_{s+1}$ sums. Thus extension works. At size $m$ we have $M(A)\ge(m^2-\Omega)/2$, which can suffice by itself. If we need a sharper result we use Section 6.

For the disjointness assertion the two starting residues have circular
distances $v'$ and $q-v'$, both at least $w_s+1$ when $v'>w_s$.
At equality $v'=w_s$ the integer intervals are adjacent, so extension
still works. A term at the half-period when $q$ is even may use either
sign. A term of height zero leaves the interval unchanged. If no
restoration is needed, (22) is vacuous. The inequality $hw_s\le M$
and the upper bound $w_s\le q-1$ continue to hold formally for an empty
interval, but no extension by positive height uses such a width.

[Interval.lean](Interval.lean) and [Restore.lean](Restore.lean) prove the double representation, gap and support counting steps with actual integer heights. [Stage.lean](Stage.lean) proves (21). Given the initial interval, the kernel bound and (22), [Recover.lean](Recover.lean) proves restoration by induction along the chain, including the resulting support inequality.

### Starting an interval

A **seed** is a selection of positions of total height $W_0$ covering $[b_1,b_2]$. If all other terms can be appended by the width rule and
\[
 2(W_0-b_2)\le W_c,                                                       \tag{23}
\]
the enlarged upper endpoint is at least $W_c/2$. Reflection gives coverage of $[b_1,W_c-b_1]$. Any proven upper bound $B\ge b_1$ can replace $b_1$. We can also vary the counts used at some levels. If a level of size $n_i$ and height $i$ can supply any count $1,\ldots,n_i-1$ while maintaining full double coverage of the desired fibre, start at count one. Once the width is at least $i$, the counts can be increased successively up to $n_i-1$ by the same interval-union argument. The level then contributes $i$ both to the starting height and to the excess of total over final upper endpoint. Two levels with independently variable counts work identically. Kernel positions cost zero.

## 5. Finite interval tests

This section describes the tests in [intervals.py](intervals.py). Each individual construction is sufficient. The independent verifier uses its own search among the constructions. A failure to find any seed for a possible case would invalidate that row.

Suppose $H$ contains between $e_1$ and $e_2$ terms of $C$. Set
\[
 n_1=c-e_2,\quad M=Lh,\quad W=P_h(n_1),\qquad
 g\le M(C\cap H).
\]
Here $n_1$ is a lower bound on the number of positive terms. For $g$ we may use $Y_{e_1}$ and also $L_{e_1}$ for $h\le128$, or just 1. Unknown actual counts are always bounded from the unfavorable side. Initially take $e_1=\max(0,c-Lh)$ and $e_2=A_h$. The computation may split this range into singletons.

### Reserving low terms

An option requiring no reserve is to construct width $L$ immediately. Another option reserves a light initial segment. In the latter case sort the positive terms by increasing height, and reserve the longest initial segment of total weight less than $L$. We check $W\ge L$. If $m'$ terms are reserved and the next height is $t$, then
\[
 m'\le m_0=\min\{ht-1,\max\{j:P_h(j)<L\}\},\qquad
 (m_0+1)t\ge L,\qquad n_1-m_0\le (L-t+1)h .
\]
We check every $t\in[1,L]$ satisfying these necessary inequalities. For the inner maximum one can start at $\min(L-1,\lfloor\sqrt{2M}\rfloor)$ and decrease. A valid weight lower bound is
\[
 W_t=\max\{W,P_h(m_0)+(t-1)(n_1-m_0)+P_h(n_1-m_0)\}.
\]
The expression at the actual $m'$ is a bound by packing the two parts separately. It decreases until $m_0$ since the next light slot costs at most $t$ and a removed slot in the second part costs at least $t$. All tests have $n_1>m_0$. On the unreserved terms, width $t$ suffices. Append the reserved terms first. The resulting width is at least $L$ by maximality of the reserve.

**Two separate blocks.** If
\[
 2(n_1-m_0)\ge M+(4-(t\bmod2))h+7,                                        \tag{24}
\]
we can take $B=2L-1$. On the interval of heights $[t,L]$ give each level surplus twice its available count minus $h$. Put $p=\lfloor t/2\rfloor$. The total surplus is at least $2((p+1)h+4)+h-1$. Cut after the first prefix with surplus at least $(p+1)h+4$. The overshoot is at most $h-1$, so both blocks meet the same bound. On a block $[u,v']$ of length $l$, every target within distance $p$ of $u+v'$ initially has at least $(l-p)h$ ordered pairs of positions in the full rectangle. Each missing position loses at most two pairs, and at most $h$ diagonal pairs must be removed. At least four ordered pairs remain, giving two unordered pairs. Thus either block supplies width at least $t$ starting at most at $2L-1$. Take the lighter one for (23). For a single test independent of $t$, the right side in (24) can be increased to $M+4h+7$, and the larger uniform bound $\max\{j:P_h(j)<L\}$ used on the left.

### Choices between two positions

Select disjoint pairs and use one position from each. If the attainable heights form an interval of width at least $w$, a pair with height difference $d'\in[1,w]$ increases that width by $d'$. Begin at width one. On $l$ consecutive levels, a pair of difference in $[a,b]$ is guaranteed when the number of positions exceeds
\[
 h\left(a\lfloor l/(a+b)\rfloor+\min(a,l\bmod(a+b))\right).                \tag{25}
\]
Indeed, in a block of length $a+b$ considered cyclically, the occupied levels and their sum with $[a,b]$ are disjoint if there is no such pair. A cyclic difference in that interval is also an ordinary absolute difference in it. A nonempty set enlarged by an interval increases by at least the interval length minus one, unless it fills the cycle, as is seen by adjoining successive translates by one. So there are at most $a$ occupied levels. The last partial block may be padded with blanks.

Use (25) with $b=w$, subtracting two positions per earlier pair. Increase the guaranteed width by $a$. Once $r$ pairs guarantee width $w$, their lower heights sum to at most $E_0=rL-w+1$. This also bounds their contribution to $W_0-b_2$ in (23). A chosen configuration for each attainable height just translates a target fibre and can be combined with any disjoint family covering a whole fibre.

There is a second kind of choice. Suppose at one integer height we can already reach $g$ different points of its fibre, starting for example with the kernel terms. If a level still has more than $h/2$ unused positions, it gives a pair with any desired nonzero difference in $H$, by intersection. Averaging over $H$, some difference of translates of the $g$ points permits the two choices to yield at least
\[
 g'=2g-\lfloor g^2/h\rfloor
\]
different points at a common new height. Indeed the average intersection is $g^2/h$, and for $g<h$ a minimizing difference can be taken nonzero. The two positions cost at most $L$ in both lower endpoint and excess. After $j$ such pairs we have used $2j$ positions.

### Restricted sums by counting matched vertices

Here is a direct proof of the parts of [GGH] we use. For a set $A$ of
$r$ distinct elements in any abelian group and $0<j<r$, there are at
least $r-1$ different sums from $j$-element subsets. There are at least
$r$ if the doubles $2x$, $x\in A$, are not all equal. In particular
the latter conclusion holds in a group of odd order, since no nonzero
difference has order two.

By complementation assume $2j\le r$. For $j=1$ this is immediate.
Otherwise take $K=r+2-j$, so $4\le K\le r$ and $2K>r+1$. Write
$N=\binom rK$. Colour each unordered pair of distinct elements by its
sum. Each colour $z$ is a matching on its set $X_z$ of endpoints.
Extend it to a matching on $A$ with at most one isolated vertex by
pairing off the unused vertices. Every $K$-set contains an edge of the
extension since at most $\lceil r/2\rceil$ elements can avoid all edges.

For each $K$-set split one unit equally over the endpoints of the
extended edges it contains. In total each matched vertex receives the
same amount, by the symmetries of a matching. Thus each receives at
least $N/r$, strictly more if a vertex was left isolated. The amount
going to $X_z$ from a $K$-set is at most its indicator of containing
the colour $z$. Hence at least $|X_z|N/r$ sets contain $z$. The inequality
is strict if $X_z\ne A$ and $z$ occurs. Indeed, in the absence of an
isolated vertex we can take a $K$-set containing both an original edge
and an added edge. It then gives strictly less than one to $X_z$.

If $2a\ne2b$ for some $a,b\in A$, there is a colour missing a vertex.
Otherwise, choosing $c\in A\setminus\{a,b\}$, the colour $a+c$ at $b$
puts $d=a+c-b$ in $A$. Since $d\ne a$, the colour $a+d$ at $c$ puts
$2a-b$ in $A$. This differs from $b$, so $2a$ is a colour, yet it
cannot occur at $a$.

Summing over the colours and using $\sum_z|X_z|=r(r-1)$ gives an
average of at least $r-1$ colours per $K$-set, strictly more when
the doubles vary. Choose a $K$-set with at least this average.
Adding the sum of its $j-2$ omitted elements translates all its
colours to $j$-element sums in $A$. This proves both assertions.
See [InternalSums.lean](InternalSums.lean) and
[StrongInternal.lean](StrongInternal.lean).

### Filling a fibre

Use the unreserved range $[u,L]$ of length $l$ with $u=t$ in the reserve option, or $u=1$ for the direct option. After setting aside the pairs for integer width, let $A'$ bound the number of remaining positions from below. In (23) use the corresponding weight bound $W_t$ or $W$. The following options supply a covered height before adding the integer-width pairs. Add $E_0$ to both the endpoint cost and the excess for those pairs.

* For $h=1$, if $A'\ge4$ and $\binom{A'}2>2l-3$, there are two pairs with the same sum. They are disjoint. Taking their union and using one pair costs at most $2L-1$ in lower endpoint. The two choices use exactly half the weight, so (23) is automatic, also after the width pairs.
* When $2A'\ge(l+1)h+4$, count ordered pairs at height $u+L$ as in (24). For each of $h$ target points choose two unordered pairs. Their union has weight at most $2h(u+L)$, so charge $(2h-1)(u+L)$ in excess.
* For $l\ge2$ and $2A'>l(h+1)$ the two largest levels together contain at least $h+2$ positions. Trim to $h+2$. For any target at the sum of their heights at least two pairs work by intersection. Charge $2L-1$ in endpoint and $hL$ in excess. If $2A'>l(h+3)$, retain both levels in full. For a level of size $d'$ and each internal count $1\le j<d'$, the number of attainable sums is at least $d'-1$ by [GGH], including the elementary two-group exception. Thus any two internal counts have at least two solutions for every target, since the sizes total at least $h+4$. Vary the counts as in Section 4 after reaching width $L$. The two levels and the width pairs reach at least half their combined weight at their upper endpoint, so (23) is automatic. The verifier can instead check the thresholds $h+2,h+4$ on the sum of the two largest level sizes directly. If $v_0=\lceil A'/l\rceil$, that sum is at least $v_0+\lceil(A'-v_0)/(l-1)\rceil$. Indeed the actual largest size is at least $v_0$, and this expression is nondecreasing in that size.
* A level with at least $\lfloor h/2\rfloor+4$ positions covers its triple height. Translate to $H$. For target $z$ choose a starter $y$, outside $z-2H$ when $|H[2]|>1$. This is possible since in that case $|2H|\le h/2$. The remaining $\lfloor h/2\rfloor+3$ positions have at least five ordered pairs of sum $z-y$. At most one is diagonal in the odd case and none in the other case. Use a level this large if $A'>(\lfloor h/2\rfloor+3)l$. Trim it to the required number, charging $3L$ and $(\lfloor h/2\rfloor+1)L$.
* After $j$ same-level choices producing $g$ points, a level of size at least $h+2-g$ suffices. Use exactly $h+2-g$ positions there, choosing one of them. Intersection gives two solutions. Charge $(j+1)L$ in endpoint and $(j+h+1-g)L$ in excess. A suitable level is guaranteed if $A'-2j>(h+1-g)l$. If the level has size at least $h+3-g$, [GGH] allows all internal counts and once again gives (23) automatically. This also works with $j=0$.

The algorithm can also do the same-level choices and the one-position construction **before** the integer-width pairs. In this order it uses no reserve and removes all $2j+h+2-g$ positions from availability for (25). For $g=h$ the last two positions contribute exactly half their total to either choice and (23) is automatic. With a reserve, a variable-count level is initially used once, and the reserved terms, disjoint from it, are appended before varying the count. Each argument works with extra unused positions. A successful lower endpoint for all possible $t$ is obtained by taking the largest of their bounds.


### Extending toward zero

The following two tests in `lower_endpoint` start afresh on the positive terms of $C$. They can lower a previously certified $B$. They give double coverage from a new starting height through at least $B-1$, so the intervals join, also after reflection.

First, fix the $j$ lightest terms, with total weight $S_j$, and write $t'$ for the next height. On the remaining levels $[t',L]$, count pairs as in (24). The centre is $S_j+L+t'$ and the guaranteed radius is
\[
 t'+\left\lfloor(2n_1-M-2j-4)/h\right\rfloor-2 .
\]
Indeed the full rectangle has at least $(L-t'+1-\text{radius})h$ ordered pairs per target. Subtract twice the missing positions and at most $h$ diagonals. For $0\le j\le J_0=\lfloor(2n_1-M-2h-4)/2\rfloor$ the radius is at least $t'$, so the intervals include $[S_j+L,S_{j+1}+L]$. When $J_0\ge0$ and $P_h(J_0+1)+L\ge B-1$, the first interval therefore allows the new lower endpoint
\[
 L-\lfloor(2n_1-M-4)/h\rfloor+2.
\]

Second, reserve an arbitrary subset of at most $u$ positive terms to use in full. Take $p\ge1$ further pairs in succession. For pair number $j=0,\ldots,p-1$ use centre $L+1$ and radius
\[
 d_j=\left\lfloor(2n_1-M-2u-4j-\kappa_j)/h\right\rfloor .                  \tag{26}
\]
Require all radii nonnegative. Let $D_2$ be the largest power of two dividing $h$, so $|H[2]|\le D_2$. Before the last pair use $\kappa_j=D_2+1$. At a prescribed height the number of ordered pairs for any target, **before** discounting diagonals, is at least $\kappa_j$. There are at most $D_2$ diagonal pairs, so a single unordered pair always exists. The last pair must yield two solutions, using also the $g$ distinct shifts supplied by the kernel. We can use the least of

* $D_2+3$, since at least three off-diagonal ordered solutions imply at least four,
* $\lfloor(h+2)/g\rfloor+1$, since across $g$ shifts there are at most $h$ diagonal solutions altogether, and
* $D_2+1$ if $g\ge2$, using a single pair for each of two different shifts.

All choices before the last can be held fixed for these two solutions, so they remain distinct as subsets. Heights in the sum of the $p$ intervals are attained by choosing the component heights first. Earlier pairs may be chosen at any available point in the required fibre, leaving the correction to the last pair. This produces the interval of centre $p(L+1)$ and radius $J=\sum_j d_j$, shifted by the weight of the reserved subset.

For $u>0$ require $2J+1\ge L-\lceil n_1/h\rceil+1$. The right hand side bounds the gaps of the sorted list of heights including zero, by counting occupied levels. The shifts by subsets of size at most $u$ then give a single interval. For fixed cardinality move from the smallest subset to the largest by increasing one index at a time, with step at most that gap bound. The smallest sum for one greater cardinality exceeds the preceding maximum by at most the first height. The largest shift is at least $P_h(n_1)-P_h(n_1-u)$ by packing. Thus $p(L+1)-J$ is a valid improvement when
\[
 p(L+1)+J+P_h(n_1)-P_h(n_1-u)\ge B-1 .
\]

## 6. Endpoints after restoration

Consider a free $m$-set as in the result with a restored interval $[B,W_m-B]$. In this section only we allow $m\ge k_0\ge20$, where $k_0$ is a lower bound used by a particular numerical test. We use one of two hypotheses.

* Case 0 has $N=n$ odd with $N\le T_m-2$.
* Case 1 has $M(A)\le\lfloor m^2/2\rfloor+1$, with no restriction on $N$.

Write $\delta=0,1$ respectively and let $a$ be the exact number of terms in $H$ at size $m$. In case 0 we have $W_m\le q+2B-2$ by uniqueness. In case 1 we have $hW_m\le M(A)+(2B-1)h$. Subtract (20), dropping $r(h-r)$, to get
\[
 0\le W_m-P_h(m-a)\le J=2B-2+\delta+
 \left\lfloor\frac{(2a-h+1-\delta)k_0+a(h-a)+6\delta-4}{2h}\right\rfloor.    \tag{27}
\]
We used $2a\le h$ and that $h$ is odd in case 0 so the coefficient of $m$ is nonpositive. A negative right hand side eliminates the case. The bound increases with $a\le h/2$. When necessary we test each exact $a$ from 0 to $A_h$ separately.

Put $R=\lceil(k_0-a)/h\rceil$ and $R'=\lceil(m-a)/h\rceil\ge R$. The largest height is at most $R'+J$. For $M_0<R$ there are at most
\[
 z=\lfloor J/(R-M_0)\rfloor
\]
missing slots at heights 1 through $M'_0=M_0+R'-R$. Each omitted slot here costs at least $R'-M'_0$ when it is replaced, compared with packing from the bottom. More explicitly, at reference height $R'$ subtract from $R'(m-a)$ the sum over $0\le t<R'$ of the number of positive terms of height at most $t$, and add the excess of all heights over $R'$ (positive parts only). This gives the exact weight. The corresponding counts for the cheapest packing are $ht$. A deficit at $M'_0$ persists through every later count. See [Omissions.lean](Omissions.lean).

### Repeating the test with a smaller endpoint

Work now with the entire $m$-set. Use all positions of positive height at most $s\le M_0$ as a seed, and kernel shifts as needed. Two sufficient tests for a covered interval $[j_1,j_2]$ are as follows.

1. Take $j_1=2\lceil(z+2)/h\rceil+1$, $s=2j_1-2+\lfloor z/h\rfloor$ and $j_2=2s+2-j_1$. For every height in this interval, reflection shows that at least $\lfloor j_1/2\rfloor$ unordered pairs of distinct heights sum to it. They supply at least $\lfloor j_1/2\rfloor h-z\ge2$ pairs for each point of the fibre.
2. Use $g$ kernel shifts from the $a$ kernel positions. At height $1\le j\le2s$ put $p=\min(j-1,2s+1-j)$ and $D=0$ for $j$ odd, $D=\min(h,gD_2)$ for $j$ even. For every target the number of solutions from one or two exterior positions with a kernel shift is at least
\[
 \left\lceil (pgh-D)/2\right\rceil+g\,{\bf1}_{j\le s}-gz.                 \tag{28}
\]
Count first with full levels. For pairs there are $p$ ordered choices of heights and at most $D$ diagonals over all shifts. For a fixed shift and target an omission eliminates at most one solution, since singleton and pair solutions use disjoint heights. Take a run of values where (28) is at least two.

For width $w=j_2-j_1+1$ require
\[
\begin{split}
 w&\ge s+1+\lfloor z/h\rfloor,\\
 h s(s+1)-2j_2 &\le P_h((R-1)h+1),\\
 w+P_h(hM_0-z)-P_h(hs)&\ge R+J,\qquad hM_0\ge z.                          \tag{29}
\end{split}
\]
The second condition implies (23). Append the available terms through $M'_0$ in order. The first condition suffices since gaps are at most $1+\lfloor z/h\rfloor$ and the width grows by the appended height. The total added weight is at least $P_h(hM'_0-z)-P_h(hs)$. This expression increases by at least one each time $M'_0$ increases by one. The third condition therefore lets us append every remaining term. Reflect, replace $B$ by $j_1$ if smaller, and repeat (27). In the first test the program uses the stronger condition $hs(s+1)\le P_h((R-1)h+1)$.

### Saturation

If $a=\lfloor h/2\rfloor$, (8) and (9) allow only $h=1,2,3,4,5,6,7,9$ in the finite calculation. In detail, (8) applies up to 128 and for $h>128$ the inequality $a^2\le5(h-1)$ suffices. For $h=2,4,6,7,9$ the kernel terms have all of $H$ as their support, as follows.

Write $E=A\cap H$. If $2|E|=h$, at least one member is an involution since otherwise $\{0\}\cup E\cup(-E)$ would have size $h+1$. Protect that single member in (1) to get $M(E)\ge2|E|=h$. If $2|E|=h-1$ and $|E|\ge3$, put $X=\{0\}\cup E$ and $\sigma=\sum_{x\in E}x$. Both $X$ and $\sigma-X$ consist of subset sums. If $x+y=\sigma$ for distinct $x,y\in X$, remove the nonzero elements of this pair from $E$. A nonempty zero-sum subset would remain. Thus any overlap satisfies $2x=\sigma$ and there is at most one such $x$ since $h$ is odd. Consequently $M(E)\ge2|X|-1=h$. See [Mirror.lean](Mirror.lean). The enumeration in `audit_kernels` in [independent.py](independent.py) also checks these small cases.

We give the stopping tests in `endpoint`. Each invokes a property of the **integer** weights, so that subsequent shifts by kernel sums do not require any splitting hypothesis on $F$.

* For $h=1$ put $v=R-1-J$. If $v\ge4$ and $T_v-5\ge R+J$, we have consecutive heights $1,\ldots,v+R'-R$ by the omissions bound. The sums of $1,2,3,4$ fill $[0,10]$ with $[3,7]$ covered twice. Append the consecutive terms, then the rest. The double interval has width at least $R'+J$ after the consecutive terms. Hence $[0,W_m]$ is filled with $[3,W_m-3]$ covered twice. If $W_m\ge q+2$ all residues have two representations, impossible. Thus $T_m\le W_m\le q+1$ and $M(A)\ge W_m-1$.
* For $h=3,5$ require $J<R-1$, and some $M_0<R$ with $z<h$ and $P_h(hM_0-z)-1\ge R+J$. The first level is full and there is no empty level through $M'_0$. At level one, sums of each internal count $j=1,\ldots,h-1$ reach the whole fibre since translating a selection within the level by $H$ changes the sum by $jH=H$. A nonzero kernel term gives a second solution by using the corresponding shift. Starting with width $h-1\ge2$ append the remaining terms in order. At $M'_0$ the width is at least $R'+J$. This covers $[1,W_m-1]$, giving $W_m\le q$ and $M(A)\ge h(W_m-1)+1$ by including the zero sum.
* For $h=2,4,6,7,9$ require some $M_0<R$ with $z\le h-2$ and $P_h(hM_0-z)\ge R+J$. There are at least two terms per level through $M'_0$. Two copies of one start $[0,2]$ with the interior represented twice. Adjoining a weight at most the current total maintains both properties. At a meeting of endpoints the two choices are distinct. This allows all terms up to $M'_0$, by which point the total reaches $R'+J$, then all remaining terms. Kernel shifts give every point at the ends and two representations at each interior point. Thus $W_m<q$ and $M(A)\ge h(W_m+1)$.


At $h=1$, if $W_m\ge q+2$, each residue with representative
$j\in\{0,1,2\}$ occurs at both $j$ and $j+q$, and the representatives
$3,\ldots,q-1$ are in the double interval. With $W_m\le q+1$ the
single coverage gives $\min(q,W_m+1)\ge W_m-1$ points. In the prime
kernel test the length $W_m-1$ of the double interval is less than
$q$, and its layers miss the zero residue. In the full-kernel test,
if $W_m=q$ the two endpoint layers give two distinct representations
at every point of the zero coset. If $W_m>q$ the interior already
covers every residue twice. This explains the three different bounds
on $W_m$.

[Fill.lean](Fill.lean) and [Endpoints.lean](Endpoints.lean) verify the three conclusions about $W_m$ and the support from the indicated single and double coverage. [Seed.lean](Seed.lean) supplies the consecutive four-term seed. [Level.lean](Level.lean) verifies the internal choices for a prime kernel and [Extend.lean](Extend.lean) proves the kernel-shift and two-ones constructions, including extension when intervals meet at one point.

For the even kernels the last bound is at least $m^2/2+h-h^2/8>m^2/2+1$. For odd saturated kernels (20) gives
\[
 hW_m\ge T_m-(h^2-1)/8+r(h-r)/2 .                                        \tag{30}
\]
The three stopping tests therefore give $M(A)\ge T_m-7$ for odd kernels, enough to exclude case 1 for $m\ge20$. In case 0 the kernels of orders 1, 3, 7 and 9 give $N\ge T_m-1$. At $h=5$ the only remaining possibility has $r=0$ and
\[
 T_m-3=5P_5(m-2)\le5W_m\le N\le T_m-2 .
\]
As $N$ is a multiple of five, $m=5s+2$, $N=25T_s=T_m-3$, and $W_m=q$.

Equality in packing puts all five lifts at every height from 1 through $s$ in the oriented set. A unique representation must have height zero or $q$, by double coverage of $[1,q-1]$. Thus it uses none or all of the exterior terms. Their sum must be nonzero since otherwise toggling all of them would give a second representation. They form full rows $ig+H$ for $1\le i\le s$, where $g$ lifts the generator. Their sum is $qg$ since the sum of all elements of $H$ is zero. Therefore $qg$ generates $H$ and $g$ generates $F$. This is exactly the exceptional cyclic case. See [Occupied.lean](Occupied.lean), [RowSum.lean](RowSum.lean) and `cyclic_exception` in [Exceptional.lean](Exceptional.lean).

## 7. Finite induction

Here we specify the calculation in [threshold.py](threshold.py) and the independent validation in [audit_threshold.py](audit_threshold.py). Every use of an enlarged loss is justified by giving a contradiction if the loss is at most a particular rate. In the odd case the exceptional conclusion is allowed throughout. Equivalently, start with a putative violation of the stated alternative, so that reaching the exception is a contradiction too.

### Computing the interval costs

Given $c,\gamma,k_0$, run Sections 4–6 for each $h\ge1$ with $h<\gamma c$, using the largest $L$ with $hL<\gamma c$. Skip only $c-Lh>A_h$, since then $C$ cannot fit. For every remaining $h$ require a seed bound $B$ and a successful endpoint test at $k_0$ for both cases permitted by the parity of $h$. Use the maximum of zero and the costs $\omega_h$. These are sufficient conditions, so a verifier may find different seeds or a smaller cost.

* For $25\le c\le170$ take $k_0=\max(c,96)$. There are 217 choices of $(c,\gamma)$ recorded under `geometry`, with $\gamma$ in thousandths. The third parameter, the cost bound $\Omega$, is an integer.
* For $97\le c<750$ one can also take $\gamma=1.3$, $k_0=\max(c,172)$, $\Omega=14c+1024$. The 653 checks permit just the uniform block test or the constructions without reserve, using only $g=1$ initially. Section 8 proves the same assertion for $c\ge750$.

### One run of the deletion test

Let $B_*$ bound $M(A)$ in a proposed counterexample. Round down to a multiple $B'$ of the protected $d$, taking $d=1$ for ordinary deletion. At size $c$ maintain a lower bound $u$ on the loss from the start, initially zero. Suppose $\ell_c$ is a known lower bound for $M(C)$ and $y_{c-1}$ is valid for the smaller set. The run terminates successfully if $u+\ell_c>B'$. Before deleting require $u+2y_{c-1}>B'$ to exclude (3), and at least two unprotected terms. Use (4), with $I$ as specified below, and
\[
 b_0=\min(u+2d,\ell_c-2d).
\]
Use `step` from Section 1, rounding **up** to a multiple of $d$.

We can optionally improve that lower bound on $\Delta$ when $c<m$. Take a row for the current $c$, and use a verified Fourier row of Section 3 with
\[
 x_0\ge2\beta c,\qquad v\ge2\eta c,\qquad
 N_0=\max(Y_m,u+\ell_c)
\]
and the six applicability inequalities after (19). All uses of this option have $b_0>5c$. Either of the following two conditions suffices.

* $2(B'-u)<c^2-\Omega$.
* All the quantities $(s-1)^2-B'+u_s$ at previously visited sizes $s>c$ exceed $\Omega$, with $u_s$ taken **before** deletion at size $s$. Additionally require either $m\ge96$ or $m^2-\Omega>2B'$.

Indeed, if $\Delta\le\lambda c$, (10) produces a kernel and hence the interval of Section 5. In the first situation (21) is immediately impossible. In the second situation (22) restores the interval. If $m<96$ we then have an immediate contradiction from (21), otherwise use Section 6. Thus we may also take $\lfloor\lambda c\rfloor+1$ rounded up to a multiple of $d$. Increase $u$ by the best certified lower bound, delete a maximizing term and continue. No assumption about the maximizing term is needed beyond (2)–(3).

### Inputs, target sizes and stopping checks

For $96\le m<172$ budget $T_m-2$ allows at most six involutions by (1). For each **exact** $0\le i\le6$ we use protected deletion with $d=2^i$ and $I=i$. For $m<96$ first produce support lower bounds $y_{i,m}$ (`inputs`), starting with $y_{i,i}=d$, $y_{i,i+1}=2d$. Zeros before these entries are unused. A trivial next bound is $\max(Y_m,y_{i,m-1}+d)$ rounded up to a multiple of $d$. An improvement to $t$ is checked by a successful run with budget $t-d\le\lfloor m^2/2\rfloor+1$. At the starting size the test uses $\ell_m=\max(Y_m,(m-i+1)d)$ and at subsequent sizes $\ell_c=y_{i,c}$. The generation test uses $y_{i,c-1}$. The last three inputs at $i=0$ are $4105,4207,4310$.

Now at $96\le m<172$ use $B_*=\lfloor m^2/2\rfloor+1$ for $i>0$ (only case 1). For $i=0$ use $B_*=T_m-2$, an upper bound for both cases. We are proving two statements under separate hypotheses. In particular, having no involutions in $A$ need not imply that $F$ has odd order. Use the trivial bound if it suffices, otherwise run the test. Record the support bound $\lfloor m^2/2\rfloor+2$ rounded up to a multiple of $d$, or the trivial bound if larger. This is valid for the next step by induction.

For $172\le m<1000$ ordinary deletion suffices. Use budget $T_m-2$, $I$ the largest possible by (1), $\ell_m=Y_m$, and $y_c=\lfloor c^2/2\rfloor+2$ for earlier sizes $c\ge96$. Only the rows with $\gamma=1.3$ and $\Omega=14c+1024$ are needed. Every run stops at size at least 97. Thus even the last generation test needs no support bound below size 96.

The eight lists under `stops` contain terminal sizes for the seven protected inductions and the ordinary induction. There are 313 Fourier rows including the one used for the infinite continuation. One can check the certificate without trusting the search for rates or improvements. Recompute the $Y_j$, verify (12)–(19) for the listed parameters, establish the geometry bounds, and allow a higher loss only under the displayed conditions. The separate checker does this with integers and rational numbers, verifying the full chains up to their recorded stopping sizes.


## 8. Infinite continuation

We prove the two statements by induction on $m\ge1000$, having proved the preceding sizes down to 96 in Section 7. All numerical comparisons in this section use rational bounds, with the shorter lists of integer checks in [constants.py](constants.py). Assume a counterexample in case 0 or case 1. In either case
\[
 M(A)\le T_m-2<0.5005m^2,\qquad N\ge M(A)\ge M(A\setminus\{x\})>0.49m^2 .
\]
Thus in case 0 the set generates the whole group. For any $h\le1.3m$ a free set of size $a$ in order $h$ has $a\le h/2<m$, hence $a\le\sqrt{5h}$ by (9) and induction. We may use $A_h=\min(\lfloor h/2\rfloor,\lfloor\sqrt{5h}\rfloor)$, also enforcing (8) for $h\le128$.

### The geometry when $c\ge750$

Take $\gamma=1.3$. We show that every feasible kernel permits cost at most $14c+1024$ and passes the endpoint argument at every $m\ge c$. This also supplies the large-$c$ rows needed in Section 7, where one may instead use (9) directly, since $h<1300$ and $a\le h/2$. Let $L$ be the padded bound from Section 4. We have
\[
 n_1=c-A_h\ge0.906c,\qquad n_1\le hL<1.3c,\qquad P_h(n_1)>L.
\]
For the last inequality use $n_1^2>2\gamma c$.

* When $L\ge11$, (24) works uniformly with $B=2L-1$. The reserve has at most $\sqrt{2\gamma c}$ terms, and $h<\gamma c/11$. The cost in (24) beyond $hL$ is bounded after moving the two subtractions to the right by
\[
 2\sqrt{5h}+2\sqrt{2\gamma c}+4h+7
 < (1.54+3.23)\sqrt c+4\gamma c/11+7 <0.7c .
\]
* When $3\le L\le10$, $h\ge74$ since $c\le Lh+\sqrt{5h}$. The occupied fraction is at least $1/\gamma-\sqrt{5/(\gamma cL)}>0.72$, by substituting $h=\gamma c/L$ in $(c-\sqrt{5h})/(Lh)$, decreasing on this range. Use $r=\lceil\log_2 L\rceil\le4$ pairs for width $L$. Take differences $1,2,\ldots,2^{r-2}$ in powers of two, then $L-2^{r-1}$. Each is at most $L/2$ and (25) with equal endpoints allows at most $2L/3$ occupied levels in their absence. Even after $2r$ removals the density exceeds $0.7$, sufficient for the triple construction in Section 5. Its excess plus the width cost is at most $(r+h/2+1)L$. This satisfies (23) by $P_h(n_1)\ge n_1^2/(2h)+n_1/2$ and
\[
 0.7^2 L/2+0.7/2\ge 1+(2r+2)/74 .
\]
Take $B=(r+2)L+1$.
* When $L=1,2$, take a pair of difference one first if $L=2$. Then take same-level pairs until $g=h$. Starting with $g=1$, after $j$ pairs the deficit is at most $h(1-1/h)^{2^j}$ by Section 5. At $j=2\lceil\log_2(2c)\rceil$ this is below one since $2^j\ge4c^2$ and $h^2<4c^2$ (use $(1-1/h)^t\le1/(1+t/h)$). We have $j\le0.03c$ at $c=750$ and at each subsequent increase just after a power of two, starting at 1024. There are still at least $0.906c-2-0.06c>\gamma c/2$ positions. Hence all choices were available, and using two more at a common level gives the final double coverage with (23) automatic. Take $B=(j+1)L+1$.

For $h\ge64$ these bounds all give $2B-1\le0.17c$. On $64\le h\le1.3c$,
\[
 \frac12-\sqrt{5/h}-\frac h{8c}-\frac1{2h}-\frac1{ch}>0.20 .               \tag{31}
\]
The expression is concave in $h$ and both endpoint bounds increase with $c$. Thus $(h/2-A_h)c-h^2/8-c/2-1>0.20hc$. This makes $\omega_h<0$ and makes (27) negative at $k_0=c$, even using the less favorable linear and constant terms from the two cases.

For $h<64$ we have $L\ge11$, since $630+\sqrt{315}<750$. Hence
\[
 \omega_h\le8\gamma c+63^2/4<14c+1024 .
\]
For $30\le h\le63$, (8) gives $((h-1)/2-A_h-4\gamma)c>h^2/8+1$ by checking at 750. This makes (27) negative.

For $h\le29$ use (27) with $k_0=m$ and $R=\lceil(m-a)/h\rceil$. We have
\[
 hJ\le 5.2m+h^2/8+1,\qquad
 R+J\le6.2m/h+1+h/8+1/h .
\]
Take $u=\lfloor m/(3h)\rfloor$. Through height $u$ at most nine slots can be missing, since $10(2m/3-h/2)>5.2m+h^2/8+1$. Use the first test of Section 6 with
\[
 j_1=2\lceil11/h\rceil+1,\qquad s=2j_1-2+\lfloor9/h\rfloor,\qquad
 w=2s+3-2j_1 .
\]
Here $s<u$ and $2h^2s(s+1)\le(m-\lfloor h/2\rfloor)^2$, sufficient for (23) by (20). The last width check is
\[
 w+P_h(hu-9)-P_h(hs)>6.2\cdot3(u+1)+1+h/8+1/h .
\]
It holds at $u=\lfloor750/(3h)\rfloor$ for each $h$, and the left side then increases by at least $6.2\cdot3$ per step. This establishes the smaller endpoint $B=j_1$. With it, (27) gives
\[
 hJ\le(2j_1-1)h+h^2/8+1<m/2 .
\]
Unless $a=\lfloor h/2\rfloor$ the unused linear saving in this inequality is at least $m/2$, a contradiction. There are no omissions through height $u$ since $h(R-u)\ge2m/3-h/2>m/2$. In all saturated cases $hT_u-5>6.2\cdot3(u+1)+1+h/8+1/h$ by the same starting-value and increment check. The exact endpoint arguments of Section 6 now apply directly with the full levels through $u$.

### Forcing a small loss

Use ordinary deletion while $c>0.75m$. Each step preserves generation, since (3) would give $M(A)\ge2M(C\setminus\{x\})>(0.75m-1)^2>0.5005m^2$. Put $u$ equal to the actual cumulative loss. The number of involutions is at most $i=\lfloor m/50\rfloor$ by (1), since $m^2<(50(i+1))^2\le2^{i+1}$ for $i\ge20$. The last comparison follows by induction from 20. A subgroup of order less than $c$ contains at most $m/10$ terms. This is automatic for at most 95 terms, and follows from the preceding support bounds for 96 or more. Thus (4) gives $x_0\ge2(0.95)c$ and $v\ge2(0.70)c$. At $c>0.95m$ we also have $x_0\ge1.88m$ and $v\ge1.68m$.

We claim $u\ge0.023m^2$ by the time $c=\lfloor0.95m\rfloor$. Write $H=u+2$ for this paragraph. The complement of the proper support has at least $H$ points. The support side has at least $8m$ throughout these steps by induction applied after one deletion. In the rounded rule after (6) we may therefore test any of the following integer values $b_0$. For $2b_0\le x_0$ it gives at least $b_0/2$. It always gives at least $vj/(2(j+1))$ since $C_j\ge vj(j+1)/2$ and the next minimum is at least as large.

* Until $H\ge0.84m$, use $b_0=H$. Since $2b_0\le x_0$ the loss is at least $H/2$. Hence the level $0.84m$ is reached within $j_0=\lfloor2m/125\rfloor$ steps. Indeed $105(j+1)2^j\le4\cdot3^j$ at $j=16$, and induction gives it for all $j\ge16$. Apply this with $j=j_0$.
* Thereafter the loss is at least $0.42m$ by taking $b_0=\lceil0.84m\rceil$.
* At $H\ge3.36m$ take $b_0=\lceil3.36m\rceil$. In the rounded rule we have $j\ge3$ since $2b_0\le x_0+jv$, $x_0\le2m+1$ and $v\le2m$. The loss is at least $(v/2)j/(j+1)\ge0.63m$.
* At $H\ge7.14m$ the corresponding choice gives $j\ge7$ and loss at least $0.735m$.

For $r$ steps beyond $j_0$ these give
\[
 200H\ge m\max(168+84r,\ 126r-84,\ 147r-336).
\]
The second line takes over at $r=6$ and the third at $r=12$. At the stopping point $r\ge0.034m$, so $200(u+2)\ge4.998m^2-336m$, sufficient for the claim. [Launch.lean](Launch.lean), [Accelerate.lean](Accelerate.lean) and [Prune.lean](Prune.lean) verify these steps, allowing $u$ to be a guaranteed lower bound throughout.

Some step with $\lfloor0.75m\rfloor<c\le\lfloor0.95m\rfloor$ has $\Delta\le1.175c$. Otherwise
\[
 M(A)>0.023m^2 + 1.175\big(T_{\lfloor0.95m\rfloor}-T_{\lfloor0.75m\rfloor}\big)
            +(0.75m-1)^2/2>0.5005m^2 .
\]
The last inequality uses $2(T_{\lfloor0.95m\rfloor}-T_{\lfloor0.75m\rfloor})\ge(0.95^2-0.75^2)m^2-1.70m$. At the small-loss step $b\ge0.023m^2$ by the two sides of $X$. The row $(\gamma,\beta,\eta,\lambda)=(1.3,0.95,0.70,1.175)$ passes the applicability checks with $N_0=0.49m^2$, already at $m=1000$ after dividing by $m$. By (10) and the geometry just proved we can take $\Omega=14c+1024$. For every $s\ge c$,
\[
 s^2-\Omega>0.75^2m^2-14m-1024>0.5005m^2 .
\]
This gives (22). Restoration and Section 6 contradict the assumed counterexample. This completes the induction.

## Sources

* [HLZ] D. Han, C. Liu and Q. Zhong, [Zero-Sum Free Subset Sums and Olson Constants](https://arxiv.org/abs/2612.03591v2), 2026, especially Lemma 2.2, Proposition 6.1 and the proof of Theorem 1.2.
* [L] C. Liu, [The minimum number of subset sums of a zero-sum-free set](https://arxiv.org/abs/2610.38373v2), 2026, Sections 6–11 and Appendix A.
* [K] Kneser's addition theorem for finite abelian groups, in the two-set formulation of [HLZ, Lemma 2.8] and the multiple-summand formulation of [L, (2.4)].
* [GGH] B. Girard, S. Griffiths and Y. ould Hamidoune, *k-sums in abelian groups*, as stated in É. Balandraud, B. Girard, S. Griffiths and Y. ould Hamidoune, [Subset sums in abelian groups](https://arxiv.org/abs/1112.1929v1), Theorem 3.2. Section 5 uses the uniform bound $|A|-1$ and the fixed-order descent also uses $|A|$ in odd order.
