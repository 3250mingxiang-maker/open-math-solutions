# A deletion test at a specified order

This argument supplies additional finite exclusions between the uniform
small and large ranges. It is a paper proof with exact integer and rational
checks. It uses the support estimates and interval lemmas in
[effective.md](effective.md). The calculation also uses the [initial deletions](cubes.md) in a short list of cases.

A claim $(n,m,E)$ in [descent.json.gz](descent.json.gz) means that **no** group
of order $n$ and exponent dividing $E$ has a free set of $m$ elements.
Only successful claims are recorded. For invariant factors
$b_1\mid\cdots\mid b_r$ one checks $\prod b_j=n$ and $b_r\mid E$.
An exclusion at $m$ implies every larger exclusion by taking a subset.

A conditional claim $(n,m,E,b)$ has the same meaning for each such group
satisfying the hypothesis about initial deletions in [cubes.md](cubes.md)
at parameters $m,b$. This hypothesis is tested in the group itself.
It concerns only free $m$-sets without involutions that generate the
whole group. All other branches of a conditional claim have ordinary
proofs.

The [generator](descent.py) uses [C++](descent_loss.cpp) to choose
discrete bounds and [additional tests](descent_rows.py) with a
[row search](descent_rows.cpp). The [verifier](audit_descent.py) and
its [row checker](audit_rows.py) check each choice independently,
including the [coset calculations](descent_fibres.py). They never assume
that the choices are best possible.
The input on groups through order 128 and the earlier support estimates
are checked by [replay.py](replay.py).

## 1. The generating group and a protected subgroup

Start with a free $m$-set. Starting from the trivial subgroup, as long as
some remaining term projects to an element of order two modulo the subgroup,
protect the term and enlarge the subgroup by it. Each enlargement doubles
the subgroup. Its elements are exactly the sums of the protected terms.
The other terms project to a free sequence by cancellation with those sums.
At termination write $i$ for the number protected, $K$ for the subgroup,
$d=2^i$. There are no involutions in the remaining sequence modulo $K$,
and this stays true on deleting unprotected terms.
If $i=0$ there were no involutions. If $i>0$ there were between one and
$i$ genuine involutions, all protected. The construction and these properties
pass to subgroups containing the terms. Since $M\ge(m-i+1)2^i$ and this
expression is nondecreasing for $0\le i\le m$, the check
$128(m-6)>n$ excludes all $i\ge7$ at the root.

For a generating set $C$ of $c$ remaining positions in $F$ of order $N$,
take the signed directions
\[
 D=(\{0\}\cup C\cup(-C))+K,\qquad
 |D|\ge x=d(1+2\lceil(c-i)/d\rceil).
\]
There are at least $\lceil(c-i)/d\rceil$ distinct nonzero projected terms,
none equal to their own or each other's negatives. We work at an upper
bound $U$ on $M(C)$, a multiple of $d$. At least two unprotected terms
remain whenever a deletion is used. As in Section 1 of
[effective.md](effective.md), the proper support
$X=S(C)\setminus(K\cup(\sigma(C)+K))$ has size $M(C)-2d$.
For the maximum loss $\Delta$ on deleting an unprotected term we have
\[
 \Delta\ge d,\qquad d\mid\Delta,\qquad
 \lambda_X(y)\le\Delta\quad(y\in D).
\]
The proof there only uses the subgroup and projected freeness properties.
Saturation by $K$ is harmless since $X+K=X$.

The lower support bounds are $d(c-i+1)$, $Y_c$, and the input $y_{j,c}$
in Section 7 of the earlier proof. For the last one take the minimum
over $1\le j\le i$ if $i>0$, otherwise take $j=0$. At $c=96$ use
$\lfloor c^2/2\rfloor+2$ in place of this last input. When $N\le128$
also use the verified small profile. For $i=0,c=3$ also use $M\ge7$ as proved at the start of Section 3. At each visited size we stop if
$U$ is below a lower bound or if $x>N$.

Initially check each possible order $N\mid n$ of the generated subgroup
with $d\mid N$. Use the exponent bound $\gcd(E,N)$ and the budget $N$.
During a chain the letter $E$ refers to the current exponent bound.
If the chosen deletion leaves a proper subgroup, the support is halved.
For every possible new order $h$ properly dividing $N$ with $d\mid h$,
start a separate check at size $c-1$ with exponent bound $\gcd(E,h)$
and budget
\[
 \min(h,d\lfloor U/(2d)\rfloor).
\]
This branch check is performed before using the next loss. Hence the
rest of the chain may assume generation and continue in $F$.

Use a maximizing deletion except for an initial segment in a conditional
claim. In that segment $N=n$, $B_{\rm initial}=n$, and $i=0$. Use
the four or five terms in [cubes.md](cubes.md) in their given order.
The successive upper bounds are
\[
 N-2,\quad N-6,\quad N-14,\quad N-30,
 \qquad\text{then } N+2-b \text{ if } b>32 .
\]
The special rows $[s,0]$ record the differences from the previous bound.
These are **absolute** bounds after a specified number of deletions.
They need no radius or moment test. Smaller-group branches at each step
are still checked as above. On all other steps, earlier budgets are used
only as upper bounds at containing sets. The proofs using them do not
require earlier terms to have been chosen by maximization.

## 2. The meaning of a radius

A lift with kernel $H$ of size $h$ uses a surjection from $F$ to a
cyclic group of order $q=N/h$ in whose generator coordinates $D$ lies
in $[-L,L]$ with $1\le L<q/2$. Take $L$ minimal for these coordinates.
Call $hL$ its cost. We have $q\mid E$, and $K\le H$ since a nonzero
projected 2-group would contain the half-period. Put
\[
 a_h=\operatorname{cap}(h)
\]
as in Section 2 of [effective.md](effective.md). When $i=0$ and $h$ is
even, decrease this upper bound if needed to $h/2-1$, by excluding zero
and at least one involution and using inverse pairs. This bound on
$|C\cap H|$ applies to any subgroup of order $h$ and also after restorations.
Orient the terms to nonnegative heights, leaving all kernel terms alone.
Each positive level has at most $h$ distinct terms by freeness. In particular
$L\ge\lceil(c-a_h)/h\rceil$.

Consider the group of pairs $(y,j)$ with $y\in F$ and integer $j$
representing its residue modulo $H$. A lift is **normalized** if the
lifts of the directions in $D$ generate this whole group.
A minimum-cost lift is normalized. Indeed, take the subgroup generated
by these lifts, divide the heights by their positive gcd $v$, and let
$H'$ consist of the first coordinates at height zero. Projection onto
$F$ is surjective. Just as in the integer lift construction of Section 3
of [effective.md](effective.md), the new heights give a cyclic quotient
of order $N/|H'|$, with $H'\le H$. The cost becomes $|H'|L/v$.
The new pair is still a lift since $N/|H'|\ge q$ and $L/v\le L<q/2$.
Equality of costs forces $H'=H$ and $v=1$. Each integer height
then has a preimage, and adding the height-zero kernel fills precisely
the allowed coset at that height. This gives the full group of pairs.
Also the oriented terms themselves generate this group in a normalized
lift. The protected terms generate $K$ at height zero and the other
directions are signed terms translated by elements of $K$.

A row $[s,R]$ with $R>0$ proposes the new bound $U-s$ on the support
after the maximizing deletion. In a row $[s,R,s']$, $s'\ge s$ allows
a stronger loss in the moment calculation alone. Put $s'=s$ when absent.
If the proposed bound fails, with $t=U-M(C)\ge0$, then
\[
 \Delta\le s-d-t\le s'-d-t.
\]
Sections 3 and 4 below rule out every normalized lift of cost below $R$
under the first inequality. This rules out **every** lift of cost below
$R$ by minimality. When using the bound, round $R$ up to the next possible
cost using $h\mid N$, $d\mid h$, $N/h\mid E$, $2L<N/h$ and
$L\ge\max(1,\lceil(c-a_h)/h\rceil)$. Use $N$ if no lift remains.
Sections 5 through 7 then rule out the second inequality.

## 3. Excluding a lift by interval coverage

Use a certified rectangle $(c,h,i,L_0,B)$ when the actual $L\le L_0$.
This means every allowed occupancy at these heights covers
$[B,W_c-B]$ twice, with $W_c$ the total height. To verify it, try the
seed and extension arguments of Section 5 of [effective.md](effective.md)
with the worst permitted positive count and lowest kernel support, or
with each possible number of kernel terms separately. The possible
numbers $a$ run from $\max(i,c-hL_0)$ to $\min(c-1,a_h)$. At each $a$ use
\[
 g=\max(\operatorname{kernel}(h,a),d(a-i+1))
\]
for kernel support. When $i=0,a=3$ also take the maximum with 7.
Among three distinct nonopposite noninvolutions in a free set there can
be at most one collision between a pair sum and a singleton. Two such
collisions would give twice a term equal to zero. Thus there are at
least seven subset sums in this case. The layer argument below can
also supply double coverage.

Write $U_j$ for the budget at a previously visited size $j\ge c$.
The width at size $j$ after successful restorations is bounded below by
\[
 w_j=P_h(\max(0,j-a_h))-2B+1,
\]
where $P_h$ is the packing cost (20) of [effective.md](effective.md).
If $w_j\ge q$ uniqueness is impossible, and if $h w_j>U_j$ the budget
is impossible. Otherwise restoration from $j$ to $j+1$ succeeds if
$w_j\ge\lfloor q/2\rfloor$ or $2h w_j>U_{j+1}$. This is exactly the
overlap or disjointness argument of Section 4 there. At the starting size
$m$ of this chain the verifier can use the endpoint test in Section 6
there, with $k_0=m\ge20$, for every possible final kernel count
$i\le a\le a_h$. Case 1 requires $U_m\le\lfloor m^2/2\rfloor+1$.
Case 0 requires odd $N\le T_m-2$. If $m\equiv2\pmod 5,\ N=T_m-3$,
we use this test only when $E<N$. Indeed the exceptional equality in
Section 6 of [effective.md](effective.md) forces the generating group
to be cyclic of order $N$, whose exponent cannot divide $E$.
Here $E$ is the exponent bound for the current group, including after a
reduction to a proper subgroup.

For $N\le1050$ the endpoint test uses the exact order and the actual
budget of this path. With $R=\lceil(m-a)/h\rceil$ in that test, take
the upper bound on the excess in (27) of [effective.md](effective.md)
to be
\[
 J=\min(q-1,\lfloor U_m/h\rfloor)+2B-1-P_h(m-a).
\]
The covered interval has length $W_m-2B+1$, so this follows directly
from uniqueness and the support bound. This sharpening applies again
after any reduction in $B$.

There is a further improvement in this exact-size test at $h=3,5$,
$a=(h-1)/2$, when $m-a=Rh$. For counting omissions use reference
height $R+1$. The cheapest packing has every slot through $R$ occupied,
so an omission through $M_0<R$ costs at least $R+1-M_0$. This also
follows from [Omissions.lean](Omissions.lean), with remainder zero.
Use $z=\lfloor J/(R+1-M_0)\rfloor$ and require $J<R$ to guarantee a
full first row. The largest height bound remains $R+J$ by the
ordinary argument with reference height $R$. These facts give the
same double coverage as in the prime kernel test there. For example,
at $N=375$, $m=27$, $h=5$, $a=2$, $B=3$ we have $R=5$ and $J\le4$.
If $J\ge0$, $M_0=2$ gives $z\le1$ and $P_5(10-z)-1\ge12>R+J$.

See [Restore.lean](Restore.lean) for the support cost of two disjoint
intervals and [Recover.lean](Recover.lean) for the analogous induction
with the coarser quadratic width bound of the uniform test.

### Counting layers by repeated heights

For a row of $r$ distinct terms and a specified number between $1$
and $r-1$ of terms to select, there are at least $r-\epsilon$ distinct
sums, where $\epsilon=1$ for even $h$ and $0$ for odd $h$. Indeed,
translate the row into the kernel. This only translates the sums by a
fixed multiple of the offset. Apply the [matching argument](effective.md#restricted-sums-by-counting-matched-vertices)
there, using that doubling is injective for odd $h$. This proves the two bounds used in this layer argument. The finer
fixed-count test below also uses the equality case, proved there.
See also Theorem 3.2 of
[Balandraud et al.](https://arxiv.org/abs/1112.1929v1).

Let $e=c-a$ and use $L$ for an upper bound on the positive heights.
A largest row at some height $j$ has at least $r=\lceil e/L\rceil$
terms. Assume $r\ge L+1$. Mark this row for a strict partial choice.
Optionally, when $L>1$ and $\lceil 2e/L\rceil\ge h+2$, mark a
second largest row as well. It has at least two terms. For each marked
row reserve one count as present and one as absent. This restricts the
range of counts while still permitting **all** choices at each count.
Let $b_0=2$ or $4$ be the number of reserved positions. Use this test only if
\[
 e-b_0\ \ge\ h\lfloor L/u\rfloor+u-1
 \quad (2\le u\le L).
\]

The remaining heights, excluding copies of $j$, have subset sums
meeting every residue modulo $j$. Otherwise take the stabilizer of
their subset sums, of index $u\mid j$, $u\ge2$. By Kneser's theorem
at most $u-2$ of the positions after reservations are nonzero modulo
$u$, while at most $h\lfloor L/u\rfloor$ are zero. This contradicts
the test. The assertion is automatic for $j=1$.
Within each residue the minimum attainable weight is at most $(j-1)L$
and gaps are at most $jL$. In any selection of at least $j$ positions
a block of at most $j$ positions has sum divisible by $j$, by considering
partial sums. Removing it proves both bounds. Complementation gives the
corresponding upper endpoint. The at least $L-1$ remaining copies of $j$
bridge these gaps. Restoring the reserved counts gives all integer heights
from $B$ through $W_c-B$ with
\[
 B=L^2\quad\text{for one row},\qquad B=L^2+L-1\quad\text{for two}.
\]
Indeed the shift is at most $L$ or $2L-1$ and $(j-1)L\le(L-1)L$.

With one row each of these heights contributes at least
$\max(g,r-\epsilon)$ points of its fibre. If $g+r-\epsilon>h$ all
$h$ points occur with at least $g+r-\epsilon-h$ representations each,
by intersection inside a group of order $h$. With two rows their sizes
sum to at least $\lceil 2e/L\rceil$. If $v=\lceil 2e/L\rceil-2\epsilon>h$
all $h$ points occur with at least $v-h$ representations each.
The other choices can be fixed arbitrarily at their prescribed counts.

### Pair costs and two adjacent target heights

In the switching construction from Section 5 of [effective.md](effective.md)
one can save some weight. For $r$ pairs providing width $w$, the sum
of their positive differences is at least $w-1$. The sum of their
higher members is at most $r(L+1)-P_h(r)$ by packing, and the weight
of all the members is at most $2r(L+1)-P_h(2r)$. Thus for the sum
of the lower members use the smaller of
\[
 r(L+1)-P_h(r)-w+1,\qquad
 \left\lfloor\frac{2r(L+1)-P_h(2r)-w+1}{2}\right\rfloor.
\]
This same cost bounds the excess of the weight on the pairs over the
top of their interval.

Here is an extra way to extend a covered interval downwards. As in
(26) there, set aside an arbitrary subset of at most $u$ of the $e$
positive positions. For $p\ge2$, $2p+u\le e$, put
\[
 a=p+{\bf1}_{g=1}+{\bf1}_{\gcd(p,h)>1},\qquad
 D=\left\lfloor
 \frac{2(e-u)-hL-|H[2]|-2a+1}{h}
 \right\rfloor .
\]
Use the largest power of two dividing $h$ as an upper bound on $|H[2]|$
and require $D\ge0$. For each group element of lifted height at
distance at most $D$ from $L+1$, the pairs with this sum form a
matching of size at least $a$. Indeed counting ordered pairs in the
full rectangle first, then subtracting twice the omissions and all
possible diagonals, leaves at least $2a-1$ ordered pairs.

Two matchings for prescribed sums at **consecutive heights** have no
common edge, and their union is a disjoint union of paths and isolated
vertices. On a hypothetical cycle, two successive steps translate by
an element of height one or minus one, with this displacement repeated
around the cycle. From two such matchings of at least $b$ edges each,
one can select $b$ disjoint edges split in any prescribed proportions.
To choose an edge of the first colour, take an end edge of that
colour if possible. This removes at most one edge of each colour.
Otherwise every nontrivial path begins and ends in the second colour,
so there are at least $b+1$ edges of that colour. Taking any edge of
the first colour loses at most two of the second. Induction proves the
claim, with the single-colour case immediate.

Consider a desired sum of $p$ pairs of height between
$p(L+1-D)$ and $p(L+1+D)$. Express the desired total height using $p$
values equal to either the floor or the ceiling of the average height.
Both values lie in the allowed range. If $\gcd(p,h)=1$, choose one
group element at each required height, and adjust both by a common
kernel element so that the prescribed counts give the desired group
sum. This is possible since multiplication by $p$ is invertible in $H$.
Use the matching argument. Otherwise first reserve **one** of the $p$
counts to correct the group sum. Prescribe the group elements at the
other $p-1$ counts as before, without adjustment. The required
correction has exactly the reserved height. Choose its pair first.
This removes at most two edges from each matching, enough to leave
at least $p-1+{\bf1}_{g=1}$ in each.

For $g\ge2$ make one selection for each of two kernel shifts. If
$g=1$, choose one extra edge of any colour with a positive required
count among the uncorrected pairs, and drop an edge of this colour
in either of two ways. These give different sets of positions.
Thus we have double coverage, using every prescribed shift by the
set-aside subset. As for (26), if $u=0$ or
$2pD+1\ge L-\lceil e/h\rceil+1$, the resulting interval extends from
$p(L+1-D)$ through at least
$p(L+1+D)+P_h(e)-P_h(e-u)$. Join it to the previous interval whenever
it reaches the old lower endpoint minus one. This operation can be
iterated and combined with the earlier extensions.

### Checking a finite list of occupancies

When the preceding estimates fall short the verifier can check every
height multiplicity vector $(n_1,\ldots,n_L)$, with $0\le n_j\le h$
and $\sum n_j=e$. Here the kernel count is fixed. At each height
of the subset sums track two lower bounds $(s,d')$ on the number
of points represented at least once and at least twice. Start with
$(g,0)$ at height zero. Each new row supplies a list of bounds for
the choices of $k$ of its terms, for $k=0,\ldots,n_j$. Their heights
are $kj$ and their support estimates are given below.

To combine two entries on disjoint terms, use
\[
 F(a,b)=\min_{t\mid h}t(\lceil a/t\rceil+\lceil b/t\rceil-1)
\]
when $a,b>0$ and zero otherwise. By Kneser the new single support
has size at least $F(a,b)$ when the two bounds are $(a,a')$ and
$(b,b')$. The double support has size at least the larger of
$F(a',b)$ and $F(a,b')$. Use $h$ also if $a+b\ge h+2$. If
$\min(a,b)\ge2$ use in addition
\[
 \left\lceil\frac{ab-h}{\min(a,b)-1}\right\rceil.
\]
In fact, select just $a,b$ distinct points with one representation
each. Of their $ab$ sums each point accounts for at most $\min(a,b)$.
When pooling contributions at the same height from **different** counts
in the last row, take componentwise maxima. From two single bounds
$a,b$ also use $a+b-h$ for the double bound since the two families
are disjoint as sets of choices.

One can stop at a prefix of rows of total weight $W'$ if the double
bound is $h$ throughout some interval $[x,y]$ with $x\le B$,
$y-x+1\ge L-\lfloor(u-1)/h\rfloor$ for $u\ge1$ remaining terms,
and $2(W'-y)\le W$. The width bound is at least the height of the
next term by packing the $u$ remaining terms against the largest height $L$. Each added positive term increases the width by
at least one, while this requirement increases by at most one.
For the weight test use a lower bound on $W$ by packing the remaining
terms. Append the others and reflect.
An upper bound $W<2B$ also suffices since the interval is empty.
Otherwise, after the last row check each height from $B$ to
$\lfloor W/2\rfloor$ and reflect. All bounds are on oriented terms
before reducing heights. For $h=1$ the verifier just computes the
sets of heights attained once or more, and twice or more, by bit masks.

### Bounds for a choice of fixed size in one row

Translate the row of $r$ points into $H$. By complementation take
$k\le r/2$. For $k=0$ the bounds are $(1,0)$. For $k\ge1$ the single
bound is $r$ by the restricted-sum theorem above, decreased by one
in the possible exceptional case where $k=2$ and $r$ is a power
of two dividing $h$. To justify the precise exception, suppose the
single support has size below $r$. We may take $2\le k\le r/2$.
In the matching proof of [Section 5](effective.md#restricted-sums-by-counting-matched-vertices)
every colour must cover every vertex, since even one strict contribution
would give a $K$-set with at least $r$ colours. Also all doubles agree.
Translate the row to contain zero. Now each element is killed by two,
and the colour of the pair $0,b$ for any nonzero row element $b$ occurs
at every vertex $x$. Its partner is $x+b$. Thus the translated row is
an elementary abelian subgroup $V$, so its size $r$ is a power of two
dividing $h$.

For odd $k$, translating a $k$-set by $V$ gives every sum in $V$.
For even $k\ge4$, changing one member gives two different sums, hence
some nonzero sum. Linear automorphisms give every nonzero sum. For
$4\mid k$ a union of cosets of a two-dimensional subspace has sum
zero. For $k\equiv2\bmod4$ we have $k\ge6$ and $r\ge16$. Take the
nonzero triples in two two-dimensional subspaces meeting only at zero.
Their six elements sum to zero and occupy four cosets of the first
subspace. Append $(k-6)/4$ whole unused cosets. There are enough since
$k\le r-10$ (at $r=16$ only $k=6$ occurs, and otherwise $r\ge32$).
This leaves only $k=2$ after complementation. In that case the $r-1$
bound suffices. Translating back changes all sums by one constant.

For $k\ge2$ choose $k-2$ positions, leaving
$t=r-k+2$. For any prescribed group element there are at least
$2t-h-|H[2]|$ ordered off-diagonal pairs completing the choice.
If $h$ is even, $k\ge3$, and $2(t+1)>h$, choose the last of the
$k-2$ positions outside the translate of $2H$ that would allow a
diagonal. Then the lower bound becomes $2t-h$. A positive lower bound
means full single support, a bound of three means full double support.

There is also a Fourier test for full double support. For a nontrivial
character $\chi$ put $S_\chi=\sum_{y\text{ in row}}\chi(y)$ and
$z_\chi=|S_\chi|^2/r^2$. We have
\[
 \sum_{\chi\ne1} z_\chi=(h-r)/r,\qquad
 z_\chi\le R_0=(h-r)^2/r^2.
\]
Use orthogonality and the complementary row. For odd $h$ one may
reduce $R_0$ to the minimum with $h^2/(8r^2)$. Indeed, rotate $\chi$
to make the row sum nonnegative real. Over the whole group the real
parts sum to zero and their squares sum to $h/2$ since $\chi^2$ is
nontrivial. The positive real parts sum to half the sum of absolute
values, at most $h/\sqrt8$ by Cauchy–Schwarz.

Use the test only for $0<R_0<1$. For a positive rational $u$ put
\[
 I_m(z)=\sum_{j=0}^{\lfloor m/2\rfloor}
   \binom m{2j}\binom{2j}{j}(1+u^2)^{m-2j} u^{2j}z^j,\qquad
 U_m=(h-1)I_m(0)+\frac{h-r}{r}\frac{I_m(R_0)-I_m(0)}{R_0}.
\]
For the elementary symmetric polynomial $e_k(\chi)$ in the row's
character values, the coefficient formula on the circle gives
\[
 u^k |e_k(\chi)|\le
 \int\prod_{y\text{ in row}} |1+u e^{i\theta}\chi(y)|\,\frac{d\theta}{2\pi}.
\]
Apply arithmetic-geometric mean to the squares of the factors.
After a rotation the integrand is bounded by
$(1+u^2+2u\sqrt{z_\chi}\cos\theta)^{r/2}$. For integer exponent $m$
this expression with exponent $m$ integrates to $I_m(z_\chi)$.
Convexity gives $\sum_{\chi\ne1}I_m(z_\chi)\le U_m$ by the chord
on $[0,R_0]$. Applying Cauchy–Schwarz over characters and angles,
with $a=\lfloor r/2\rfloor$, yields
\[
 u^{2k}\left(\sum_{\chi\ne1}|e_k(\chi)|\right)^2\le U_a U_{r-a}.
\]
Fourier inversion now gives more than one representation at every
point if $\binom rk>h$ and
$U_a U_{r-a}<u^{2k}(\binom rk-h)^2$. The programs try
$u=j/24$ for $1\le j\le24$ and check the inequalities with integers
or rational numbers.


### Refining a restricted sumset via smaller groups

For given $h,n,k$ the row bounds $(s,t)$ concern choosing $k$ of $n$
distinct points in a group of order $h$. In addition to the preceding
estimates one can use the following recursion. In prime order use
$s\ge\min(h,1+k(n-k))$ by the Dias da Silva–Hamidoune bound, proved
in [Restricted.lean](Restricted.lean). Here and in the following list
an inequality for a support means an available lower bound.

* Select one position. Pool contributions excluding and including it
  from the bounds at $(n-1,k)$ and $(n-1,k-1)$ whenever $0<k<n$.
  If their single-support bounds are $v,w$ respectively, also use
  \[
  t\ge h-\lfloor n(h-v)/k\rfloor,\qquad
  t\ge h-\lfloor n(h-w)/(n-k)\rfloor .
  \]
  Indeed points with at most one representation are missed on
  excluding each of at least $k$ positions, while there are at most
  $n(h-v)$ such incidences. For the second inequality require inclusion
  of a position and count the $n-k$ positions avoided by any unique
  representation.
* For $p=2$ or $3$ dividing $h$, take a quotient of order $p$ with
  kernel of size $m=h/p$. It exists by the finite abelian group
  structure theorem. Try every allocation $n_0+\cdots+n_{p-1}=n$
  with $0\le n_j\le m$. Sorted sizes suffice as all permutations of
  the quotient are affine, inducing an affine change on fixed-size
  sums. For each allocation apply the bounds recursively at order $m$.
  Keep the total number chosen and the residue of the sum in the
  quotient. Combine disjoint choices by the product and pooling rules
  above with fibre size $m$. A change of the chosen representatives
  only translates the sets being combined. Add the lower bounds over
  residues, then take componentwise minima over the allocations.
  Use the maximum of the valid lower bounds from the different tests.

In one specific application the row already includes a height-zero
set of $a=c-e$ terms with support of size at least $g$. This occurs
**only** for the single positive level $L=1$ in a normalized lift.
Identify the positive terms with a set $Y$ of $e$ points in $H$ by
subtracting any one of the terms. Their differences, together with
the height-zero terms, generate $H$. Indeed, these generate the image
on quotienting the group of pairs by the chosen height-one term.

For an index $p$ subgroup $B$ use the preceding test with $Y$ spread
over at least two cosets, and combine the resulting bounds with
$(g,0)$ at order $h$. For the alternative where $Y$ is in one coset,
there must be a height-zero term outside $B$ by generation. It supplies
two disjoint translates of the restricted sums in that coset. Thus one
can use twice the order-$m$ bounds for $e$ terms. This alternative is
omitted if $a=0$ or $e>m$.

When $4\mid h$, there is also a quotient of order four, either cyclic
or elementary abelian. Try both. First require the occupied residues
to have differences generating the quotient. In the cyclic case
this requires both parities. Rotations and reflections allow the
smallest cell first and the second no larger than the last.
In the elementary case at least three residues are required and all
permutations are affine, allowing sorted cell sizes. Use the same
disjoint count recursion over the four residues with kernel order
$h/4$, then combine with $(g,0)$. If the required generation in
the quotient fails, $Y$ is in a single coset of a subgroup of index
two in $H$. Use the disjoint translate test at order $h/2$, including
the same exceptions. The check takes the minimum over the alternatives
before using an improvement.

For $L=1$ take the sum over $k$ of the resulting single bounds as a
lower bound on the lifted support, and use any resulting central
interval of layers with double bound $h$. The program limits the
orders for the quotient refinements to 50, 36 and 48 for quotient
sizes two, three and four. No conclusion depends on these limits
being optimal.

## 4. Excluding a normalized lift by support and loss

The following test is particularly useful when the height range is
short compared with the quotient order. We work in the group of pairs
before reducing heights. Write $A$ for the $a$ terms at height zero,
$e=c-a$ for the positive count, and $g$ for the lower bound of Section 3
on $M(A)$. Orienting by signs translates each support and preserves its
size, both for $C$ and for a deletion. Thus a lower bound on the loss
of an oriented positive term is legitimate.

### Ordering the terms

For $j$ of the positive terms together with $A$, the support before
reducing heights has size at least
\[
 P(j)=g+T_j+\left\lceil
          \frac{j(g-1)}2+\frac{j\eta}6\right\rceil,\qquad
 \eta={\bf1}_{i=0,\ a\in\{1,2\}} .
\]
Start with $A$ and adjoin the terms in nondecreasing order of height.
Adjoining $y$ increases support by at least the number of currently
occupied classes modulo $\langle y\rangle$. Each occupied class is a
finite nonempty part of a translate of an infinite cyclic group.
All earlier positive singletons give distinct classes since their heights
lie between 1 and the height of $y$. Singles of smaller height do not
coincide with any of the $g$ selected kernel sums including zero. In the
same row the only coincidences come from terms $y+x$ with $x$ one of
the $g-1$ nonzero kernel sums. With a random order in the row, each such
possible loss occurs with probability one half. Adding these bounds and
using integrality gives the claim with $\eta=0$.

When $\eta=1$, all kernel sums are used and some nonzero kernel sum
$v$ has its negative missing. For one term this uses the absence of
involutions. For two, neither term is its own negative, nor can they
pair with each other, and there is just one other nonzero sum.
In a row of $n$ points the directed edges $y\to y+v$ have indegree
and outdegree at most one and no reverse edges. From $b$ such edges
one may select at least $b/3$ disjoint edges by greedily removing at
most three edges at once. Order the row by a random permutation of
blocks, using these pairs in their specified order and all remaining
positions as singletons. Each selected edge avoids a loss which had
probability one half. Other edges between blocks retain the earlier
probability. Together with the $n-b$ absent edges this improves
the earlier estimate by at least $(n-b+b/3)/2\ge n/6$ in that row.

### The projection using one summand

For the last positive term $y$, of height $L$, project the lifted
group by $\langle y\rangle$. This quotient $Z$ has order $hL$.
The other $e-1$ positive terms project to distinct nonzero points and
$H$ embeds. The projected terms generate $Z$ by normalization. Let
$V$ be the support of all these terms, including the kernel terms.
Thus adjoining $y$ in the lift gains at least $|V|$ points.

Here is an elementary lower bound $f(k)$ for the support of $k$
distinct nonzero terms when the support has trivial stabilizer.
Put $f(0)=1$. Starting with $z_0=1$, for $0\le j<k$ set
\[
 z_{j+1}=z_j+\max\left(1,
       \left\lceil z_j(k-j+1-z_j)/(k-j)\right\rceil\right),
 \qquad f(k)=\max_{1\le j\le k}(z_j+f(k-j)-1).
\]
Choose greedily a largest gain at each step. For current support of
size $z$ the sum of the overlaps along the $k-j$ remaining directions
is at most $z(z-1)$ by counting ordered pairs. Each gain is positive
since any period persists on adding summands. For $t=k-j$ the next
size is at least $\max(z+1,\lceil z(2t+1-z)/t\rceil)$, nondecreasing
on the positive integers since the quadratic is increasing up to $t$
and from there the linear bound suffices. This proves the bounds $z_j$.
Apply Kneser to the prefix and the remaining terms to obtain $f(k)$.

If $V$ is aperiodic, Kneser and this recurrence give
$|V|\ge g+f(e-1)-1$. If $V$ is full use $hL$.
Otherwise let its nontrivial stabilizer have size $s$. Its index is at
least three, since the terms generate and a quotient of order two
would be filled. At most $s-1$ of the positive terms besides $y$ project
inside the stabilizer. At most
$\min(a,\operatorname{cap}(\gcd(h,s)))$ kernel terms do, by intersection
with the embedded $H$. At least one term projects outside. Consequently
\[
 |V|\ \ge\ s\left(1+\max\{1,c-s-\min(a,\operatorname{cap}(\gcd(h,s)))\}\right)
\]
by applying Kneser in the quotient. Let $v$ be the least of all the
applicable bounds across these cases, testing every $s\mid hL$ with
$1<s\le hL/3$.

### The cost of reducing the heights

The sum of heights $W$ is at most $e(L+1)-P_h(e)$ by reversing
the packed levels. Any layer or interval test in Section 3 with lower endpoint $B$
and at least $z$ points per layer bounds
$z\min(q,\max(0,W-2B+1))\le U$. Thus when $zq>U$ we may take
$W\le\lfloor U/z\rfloor+2B-1$. Full double coverage also gives
$W\le q+2B-2$ by uniqueness. Use the smallest available upper bound
$W_0$. Reducing to $F$ loses at most
\[
 D_0=h\max(0,W_0-q+1)
\]
points, since the layers of heights $0,\ldots,q-1$ project injectively.
Reduction cannot increase the support of the deletion. We conclude
\[
 M(C)\ge \max(P(e),P(e-1)+v)-D_0,\qquad \Delta\ge v-D_0 .
\]
For each possible $a$, it suffices that the first bound exceeds $U$
or the second exceeds $s-d$ in the proposed loss row of Section 2.
Here $s$ again denotes the proposed decrement, independent of the
period used above.

### Deficit before reducing heights

A second test for wraparound uses the lifted supports of the positive
prefixes. Let their heights in nondecreasing order be
$\ell_1,\ldots,\ell_e$. Put
\[
 t_j=L-\lfloor(e-j)/h\rfloor,\qquad
 v_j=\max\{j,g,\min(2j-2,g+f(j-1)-1)\}.
\]
We have $\ell_j\le t_j$. Let $\Gamma_j$ be the subgroup generated by
the first $j$ terms together with $A$, in the group of pairs $\Gamma$.
By normalization $\Gamma_e=\Gamma$. Write $J=0$ if $\Gamma_1=\Gamma$,
and otherwise take the last $J$ for which $\Gamma_J$ is proper.
The gain in lifted support at step $j$ is at least the number of
classes of the preceding support modulo the term being added. There
are at least $\max(j,g)$ such classes. The $j-1$ earlier positive
terms give distinct nonzero classes, and the kernel embeds.

For $j>J$ the projected terms generate the whole quotient of size
$h\ell_j$. The preceding one-summand argument bounds the gain below by
$\min(h\ell_j,v_j)$. In the proper periodic case of period $s\ge2$
one may drop the kernel terms from the count of outside positions
and still have the lower bound
$s(1+\max(1,j-s))\ge 2j-2$, because there is at least one outside
term among all projected terms.

If $J>0$, the projection of $\Gamma_J$ has index at least two modulo
the term at step $J$, since that term belongs to $\Gamma_J$. Thus
$2\max(J,g)\le h t_J$. Also
\[
  \ell_j\le t_J-2\lfloor(J-j)/h\rfloor\qquad(1\le j\le J).
\]
Indeed if the positive generator of the heights of $\Gamma_J$ is at
least two, the occupied heights have spacing at least two. Otherwise
the subgroup at height zero has index at least two in $H$, so each
row contains at most $h/2$ points of $\Gamma_J$.

Consequently $h(1+W)$ exceeds the lifted support by at most
\[
 h-g+\max_J\left(
 \sum_{j=1}^J (h t_J-2h\lfloor(J-j)/h\rfloor-\max(j,g))
 +\sum_{j=J+1}^e (h t_j-v_j)_+\right).
\]
Take the first sum to be zero for $J=0$. For positive $J<e$
impose the preceding index restriction. Call this bound $D_1$.
If $W\ge q$, reduction loses at most $h(1+W-q)$, so $M(C)\ge N-D_1$.
Thus when $N-D_1>U$ it suffices to exclude the case of no wraparound,
using the previous tests with zero penalty.


### Freezing a prefix of the list of heights

Here is a sharper version of the deficit test. Write
$D_j=h(1+\ell_1+\cdots+\ell_j)-M_j$, where $M_j$ is the size of the
support of the first $j$ positive terms together with $A$, still in
the group of pairs. Fix
\[
 S=N-U-1,\qquad P_j=g+\lceil j(j+g)/2\rceil,\qquad
 u_j=(h t_j-v_j)_+,\qquad T'_j=\sum_{r=j+1}^e u_r.
\]
We have $M_j\ge P_j$ by the ordering argument, even if a particular
prefix cuts through a row. If $D_e\le S$, then $W\ge q$ is impossible
as above.

For a known prefix of size $j$ we can bound $D_e$ by $D_j+T'_j$ if
$J\le j$. For $1\le J<e$ satisfying $2\max(J,g)\le h t_J$, the first
term outside the proper subgroup at step $J+1$ doubles the support.
Its gain is therefore at least $P_J$. Put
\[
 B_J=\min(u_{J+1},h t_{J+1}-P_J)+T'_{J+1},
 \qquad V_J(a)=a t_J-2(P_h(a)-a).
\]
The height bound for the last $a$ terms of this proper prefix gives
a sum at most $V_J(a)$. Thus $D_e\le h(1+V_J(J))-P_J+B_J$.
If this is at most $S$, omit this $J$ in what follows. For the
remaining possibilities with $J>j$ we have
\[
 D_e\ \le\ D_j+hV_J(J-j)-\sum_{r=j+1}^J\max(r,g)+B_J .
\]
This uses only the basic singletons bound until the doubling.
Consequently, define $E_j$ as the maximum of $T'_j$ and the corrections
to $D_j$ on the right for the remaining $J>j$. Including $J=j$
is also safe. The condition $D_j\le S-E_j$ suffices. Here $J$ and the
ordering inside a tied row may depend on the putative set. A support
bound $P_j$ applies to the actual prefix as a set in its own right,
since reordering that prefix does not change its support. The estimate
at $J+1$ uses exact doubling because the new summand is outside
$\Gamma_J$ and the old support is contained in $\Gamma_J$.

The verifier may apply this test to partial lists of row occupancies.
If $j$ positive positions with total weight $w$ are fixed, one can
stop whenever some $k\ge j$ has
\[
 h\Big(1+w+\sum_{r=j+1}^k t_r\Big)-P_k\le S-E_k .
\]
Alternatively use the row bounds of Section 3 to count single support
of the known prefix and hence bound $D_j$ from above. Fill rows in
increasing order, omitting completions incapable of giving $W\ge q$,
or of using the prescribed maximum $L$ and gcd one. If every completion
has been ruled out, we may take $W\le q-1$ in this case.

### Retaining the height information during restoration

There is a useful conditional lower bound on the weight $W$. In a
failed step, deletion of any unprotected position gives support of
size **at least** $U-s+d$, since the maximum loss satisfies
$\Delta\le s-d-t$. Deleting a term at the actual maximum height $L$
leaves support on at most $1+W-L$ layers. Also, the remaining positive
heights have weight at least $P_h(e-1)$. The first and last layers
of this deletion have at most $\min(h,2^a)$ points. They coincide
before reduction only if $e=1$. Put $p=\min(e,2)(h-2^a)_+$. Then
\[
 W\ \ge\ L+\max\{P_h(e-1),\lceil(U-s+d+p)/h\rceil-1\}.
\]
If $\max(P(e),P(e-1)+v)-U$ or $v-(s-d)$ is positive, the largest of
these differences is a lower bound for $D_0$ computed from the
**actual** $W$. Thus for a positive difference $r$ require also
$W\ge q-1+\lceil r/h\rceil$. Reject this case immediately if the
preceding deficit bound rules out wraparound.

These tests may be applied separately at each starting kernel count
$a$. With a lower bound $V$ on $W$ and a double interval as in
Section 3, redo the restoration calculation using instead the widths
\[
 \max\{P_h((j-a_h)_+),\ V+P_h((j-c-a_h+a)_+)\}-2B+1
 \qquad(c\le j\le m).
\]
The second quantity inside the maximum follows by keeping the original
weights and counting only the additional positive terms. At most
$a_h-a$ restorations can be in the kernel. The positivity orientation
of each further term uses the shortest signed representative, and the
positive level capacity still holds for the whole restored set.
This calculation uses the same endpoint test as before.

For $L\le38$ there is also a direct check of the possible weights.
Try all occupancies summing to $e$, with at least one term of height
$L$ and with greatest common divisor of the occupied heights equal to
one, as required by normalization. Keep only weights between the
lower and upper bounds. Use the row calculation in Section 3 to
get single and double support bounds at each integer height, starting
with $(g,0)$ in the kernel. For each residue modulo $q$ take the
largest single bound and largest double bound among its heights.
These remain valid on reduction as every individual layer projects
injectively into its coset. For $h=1$ the verifier can count exactly
up to multiplicity two after folding the layers into residues. A
unique residue is necessary by freeness. The sum of the single bounds over the
residues must be at most $U$. At least one double bound must be less
than $h$ by uniqueness. Also use every height certified fully double
up to $\lfloor W/2\rfloor$, and its reflection by complementation.
Test the resulting central interval by the adjusted restoration above,
with this particular $W$. If no occupancy survives, that possibility
for the lift has been ruled out. The generator limits the amount of
work done in this test. The verifier completes every required test.


### Counting both ends during restoration

One can test a putative separation of intervals more closely in the
calculation with a fixed initial count $e$. Use the original height
bounds, always before reduction. Write $I$ for the larger of the
lifted lower bound on the initial support and $U-s+2d$.
The latter bound holds under the failed-step hypothesis of Section 2
because the loss is at least $d$. It also holds for the lifted
support since reduction cannot increase its size.

Suppose that at stage $j$ there are $t$ kernel terms and $r=j-t$
positive terms. Put
\[
 v=\max(V+P_h(r-e),P_h(r))+1-2B,
\]
a lower bound for the actual central width $\ell=W_j+1-2B$.
Apply the refinement only with positive widths throughout. If a
restoration of height $z\le\ell$ joins the two intervals, the lifted
support increases by at least $hz$. Indeed the union contains the full
extended interval with its $h(\ell+z)$ points. Keep the old support
below the interval and the translated old support above it. These are
disjoint from the extended interval and their sizes add to the old
size minus $h\ell$. The rule includes $z=0$.

It follows that the lifted size $M_j^*$ at stage $j$ satisfies
\[
 M_j^*\ge \max\{I+hP_h(r-e),\ h\ell+2g_t,\ g_t+\lceil r(r+g_t)/2\rceil\},
\]
with $g_t$ the kernel support bound for the $t$ terms. The second
term counts both outside end layers since $B\ge1$. The third follows
from the ordering argument.

Suppose now that the next restored term has height $z>\ell$.
The two central intervals are disjoint before reduction. Retain
the same outside contributions. This gives $M_{j+1}^*\ge M_j^*+h\ell$.
All heights then lie between zero and
$\ell+2B-1+\lfloor q/2\rfloor$. Even after reducing heights,
\[
 M_{j+1}\ge M_j^*+h\big(\ell-(\ell+2B-\lceil q/2\rceil)_+\big).
\]
The lower bound with the preceding maximum is nondecreasing in
$\ell$. Substitute $v$ and check each feasible $t$ from $a$ to
$\min(a_h,j-e)$. If all possibilities exceed $U_{j+1}$ or were
already ruled out by the original width tests, restoration succeeds.
Indeed $\ell-(\ell+2B-\lceil q/2\rceil)_+$ is
$\min(\ell,\lceil q/2\rceil-2B)$, even when the second entry is
negative. The outside contributions are taken strictly below $B$ and
strictly above $W_j-B+z$, respectively. Their disjointness is needed
only in the lift, before the stated reduction penalty.
This procedure is monotone in the lower bound $V$ on the initial
weight. Consequently it may be applied to all completions of a
partial list of heights using any common lower bound for their weights.

## 5. Word counts at the specified order

We now have a lower bound $R$ on the cost of every lift. Write $A_r$
for a lower bound on $|rD|$, using $A_0=d$ only as the initial mass
of directions of zero boundary, namely $K$. At $r\ge1$ consider
every possible stabilizer $H$ of a **proper** $rD$. Its order $h$
is divisible by $d$. In the quotient of order $q=N/h$, all the sums
of one through $r$ copies of $D/H$ have trivial stabilizer, since
any period persists. Here $D/H$ denotes the image, including zero.
The initial lower bound on its size is
\[
 l=\max(3,\lceil x/h\rceil,1+\lceil 2(c-a_h)/h\rceil).
\]
The last term counts the directions outside $H$. All true involutions
are in $K$. A symmetric generating set containing zero, of size at
most two, would already fill its quotient. At odd $q$ round cardinality
bounds for these symmetric sets up to odd integers.

For $j\le r$ write $b_j$ for the current quotient bounds. Use
$1+j(l-1)$ by Kneser. For $1\le k\le j/2$ use
$b_{j-k}+b_k-1$ as well. If $b_{j-k}+b_k>q$, the sum would fill the
quotient. The following refinement permits a gain of one when
\[
 b_k\le 2k L_h,\qquad
 b_k+b_{j-k}<q\quad\text{or }q\text{ odd},
\]
where the first condition is required in either case.
Here $L_h=\max(1,\lceil R/h\rceil,\lceil(c-a_h)/h\rceil)$, taken
infinite if $q\nmid E$ or $2L_h\ge q$.

To see this, apply the Hamidoune–Plagne theorem, stated as Theorem 3.1
of [Balandraud et al.](https://arxiv.org/abs/1112.1929v1), in the
quotient to $B=k(D/H)$. It contains zero and generates, and $|B|\le q/2$
since $2B$ is proper. The theorem gives a subgroup $J$ such that
$|B+J|<\min(q,|B|+|J|)$ and the image of $B$ is a progression or
a Vosper set.

In fact $J$ is trivial. Fewer than $|J|$ points in the occupied cosets
are missing in total. Thus the sum of two distinct occupied fibres
fills the sum coset. A fibre at a non-self-inverse residue has size
greater than $|J|/2$ by symmetry, so its double fills its coset too.
For a self-inverse residue the sum coset is $J$, already filled by a
largest fibre and its negative. Hence $2B$ is $J$-periodic, proving
the assertion by aperiodicity.

In the progression case the step generates, and $B=[-w,w]$ in those
coordinates. Here the two distances from zero to the first missing point
are equal by symmetry. Since $4w+2\le q$, the first $k$ multiples
of each member of $D/H$ lie in this interval without wrapping.
Therefore $D/H$ lies in $[-\lfloor w/k\rfloor,\lfloor w/k\rfloor]$,
giving $w\ge kL_h$. Thus $|B|\ge2kL_h+1$ and the refinement follows by
Kneser. In the Vosper case adjoining $B$ to any set $Y$ with at least
two points gives at least $\min(q-1,|Y|+|B|)$ points. The only
possible loss at $q-1$ when $b_k+b_{j-k}=q$ requires even $q$,
since the missing point must be a nonzero involution.

Take the minimum of $h b_r$ over surviving possibilities and $N$.
After each radius apply any lift bound of Section 6 below and round
up to a multiple of $d$. Raise the earlier quotient bounds, when used
at subsequent radii, to at least $\lceil A_r/h\rceil$. This is valid
because a set of size at least $A_r$ meets at least that many cosets.
The calculations of quotient bounds for a given $h$ are conditional
on having a proper aperiodic sum at the radius being considered. If
a bound reaches $q$, that possibility for $h$ is eliminated at this
and every later radius.

## 6. A short lift gives large word counts

Here we work in a normalized lift of Section 2. For this section only
reuse $E,F,d$ with **local** meanings to simplify the notation.
Specifically $E$ is the set of lifted directions, $d=|E|$,
and $F$ is an auxiliary quotient of the group of pairs.

Suppose the lifts generate an abelian group $\Gamma$ with a surjective height
map to $\mathbb Z$, kernel of size $h$. Let $E=-E$ generate $\Gamma$,
contain $0$, have size $d$, and have maximum height $L>0$.
Fix $g\in E$ of height $L$. Write $F=\Gamma/\langle 2g\rangle$ of
order $Q=2Lh$, $T$ for the projection of $E+g$, and $W$ for the
residues with two preimages there. Put $t=|T|, w=|W|$.
Heights range from $0$ to $2L$, hence $t+w=d,\ w\le t$.
The extreme pair $0,2g$ lies over $0$. Both $T$ and $W$ are
symmetric, $T$ generates $F$ and contains the order-two residue
$\bar g$. All of $W$ lies in the kernel of height modulo $2L$.

We prove
\[
 |2E|\ge d+\min(Q,7d/5),\qquad
 |rE|\ge d+(r-1)\min(Q,3d/2)\quad (r\ge3).
\]
The fibres are subsets of translates of an infinite cyclic group.
Using the ordinary integer sumset inequality in each fibre and counting
how many fibres have at least one, two, three or four points gives
\[
 \begin{aligned}
 |2E|&\ge |2T|+|T+W|+|2W|,\\
 |3E|&\ge |3T|+|2T+W|+|T+2W|+|3W|.
 \end{aligned}
\]
For $i\ge2$, adjoining either $0$ or $2g$ to $(i-1)(E+g)$
and including the new residues gives
\[
 |iE|-|(i-1)E|\ge |iT|
 \ge\min(Q,(2i+1)t/3).
\]
Indeed if $iT\ne F$, apply Kneser's theorem modulo its stabilizer.
The symmetric generating set containing zero in the quotient has at
least three points, since one or two would fill the quotient.
As $t\ge d/2$, the last display suffices for all steps from $i=4$
onward. If $2T=F$, it applies with gain $Q$ at every step.

Suppose then $2T\ne F$. Put $H=\operatorname{Stab}(2T)$, $s=|H|$,
$j=|T+H|/s\ge3$. Thus $t\le js$, $|2T|\ge(2j-1)s$ and $Q\ge2js$,
since over half the quotient would double to all of it.
If $j=3$, then $\bar g\in H$. Otherwise three residues including
zero and a nonzero involution would consist of zero and two
involutions, doubling to their entire quotient. With $\bar g\in H$,
each coset of $H$ contains at most $s/2$ points of height zero modulo
$2L$. In particular $w\le 3s/2$ when $j=3$.

**Two sums.** We strengthen the displayed bound for two sums. Except in
two cases specified below, we obtain $|2E|\ge5d/2$ under our standing
assumption $2T\ne F$.

First suppose $W\subseteq H$, and let $b$ be the size of the subgroup
$H$ at height zero modulo $2L$, meaning the intersection with that
height kernel. Thus $b\mid h$ and $w\le b$. Since
$|2E|\ge d+(2j-1)s$ and $d\le js+b$, we are done for $j\ge5$.
For $j=3$ the same conclusion holds if $s\ge3b$, and for $j=4$
if $s\ge2b$. Thus the exceptions are

* $j=3,\ s=2b$, when $d\le7b$ and $|2E|\ge d+10b$,
* $j=4,\ s=b$, when $d\le5b$ and $|2E|\ge d+7b$.

In particular the weaker bound with $7d/5$ always holds. The calculation
can use $b\mid N$ in the original notation, because the finite group
at height zero embeds in the original group. To give a more precise
bound, temporarily denote the protected subgroup's size by $d_0$.
Its image still has order $d_0$, preserves $T$ and hence is in $H$
at height zero modulo $2L$. Thus $d_0\mid b$. In the coset $\bar g+H$,
the slice $\bar g+(H\cap\ker(\text{height}))$ has at most
\[
 z_0=\min(b,d_0(1+2(\operatorname{cap}(b)-i)))
\]
members of $T$. Indeed the preimages, before translation by $g$, are
at height zero. The corresponding subgroup of order $b$ contains all
protected terms and at most $\operatorname{cap}(b)-i$ other terms.
For $i=0$ the usual involution-free improvement to the capacity applies.
The two exceptional bounds on $d$ can therefore be decreased to
$6b+z_0$ and $4b+z_0$, respectively.

Suppose now $W\not\subseteq H$. If $j=3$, the quotient is cyclic
of order at least six and $T$ projects to $0,\pm a$ for a generator
$a$. So does $W$. Translating the two outer parts of $T$ by
representatives of $\pm a$ in $W$ gives $|T+W|\ge2t-s$.
Also $|2W|\ge3w/2$, for otherwise Kneser's theorem puts $W$ inside
a subgroup $2W$, impossible since $2W$ projects to precisely five
residues including a generator. Thus
\[
 |2E|\ge4s+2t+3w/2\ge5(t+w)/2
\]
by $t\le3s$ and $w\le3s/2$.

We are left with $j\ge4$, so $|2T|\ge7t/4$. If $|2W|\ge5w/3$,
then $T+W$ contains the disjoint sets $2W,\bar g+W$. Also
\[
 |T+W|\ge\min(t+w/2,10w/3).
\]
If $W$ occupies at least two cosets of the stabilizer of $T+W$,
Kneser gives $t+w/2$. Otherwise the stabilizer contains $2W$
and $T+W$ covers at least two such cosets unless it is all of $F$.
In the full case use $Q\ge2t$. Therefore
\[
 |2E|\ge 7t/4+5w/3+\max(t,8w/3,\min(t+w/2,10w/3))\ge 5(t+w)/2,
\]
splitting at $t=4w/3$ and $t=10w/3$.

Otherwise $B=2W$ is a subgroup. Indeed the image of $W$ modulo
the stabilizer of $2W$ has fewer than three points by Kneser.
A symmetric image of size two containing zero would be a subgroup
of order two, contradicting trivial stabilizer of its double.
Put $z=|B|$, so $w\le z<5w/3$, and let $k$ be the number of
$B$-cosets met by $T$. We have $k\ge2$ since $B$ has zero height
and $\bar g\in T$. Moreover $t\le(k-1)z$. Otherwise fewer than
$z$ positions in the occupied cosets are missing, and as in Section 5
we get $B\le H$, contrary to $W\not\subseteq H$.

We have $|T+W|\ge\max(t,z+(k-1)w)$ since $2W=B$. For $k=2$ use
$|2E|\ge2|T+W|+z\ge3z+2w\ge5(t+w)/2$. For $k\ge3$ we need only
\[
 z+\max(t,z+(k-1)w)\ge3t/4+5w/2 .
\]
For $k=3,4$ use $t\le(k-1)z$ and $w\le z<5w/3$. For $k=5$ the
same works up to $z=3w/2$. Above this use $t$ for $t\ge4w$ and
$z+4w$ otherwise. For $k\ge6$ split at $t=6w$.

When computing the bound at radius two, take the minimum of
$x+2R$, $\lceil5x/2\rceil$ and the exceptional bounds $x+10b$,
$x+7b$ over all applicable divisors. Each exceptional case requires
its upper bound on $d$ to be at least $x$.

**Three sums.** We still assume $2T\ne F$. Since $Q\ge2t$, we have
$|3T|\ge2t$. If $W\subseteq H$, then
\[
 |3E|\ge |2E|+|3T|\ge (2j-1)s+d+2t\ge 4d,
\]
since $t+3w\le (2j-1)s$ by $w\le s$, improved to $s/2$ for $j=3$.
Otherwise $|2T+W|\ge |2T|+s\ge2t$ because $W$ contains a point
outside the stabilizer. If $|2W|\ge3w/2$, then $T+2W$ contains
the disjoint sets $3W,\bar g+2W$, so $|T+2W|+|3W|\ge4w$.
If $B=2W$ is a subgroup of order $z<3w/2$, this last inequality
also holds when $T$ occupies at least three $B$-cosets.
In both cases $|3E|\ge4d$.
In the remaining case $T$ occupies two $B$-cosets, so $Q=2z$
and $T+2W=F$. The first three terms of the fibre bound for $3E$
are then all $Q$, giving $|3E|\ge 3Q\ge d+2Q$ since $d\le2t\le Q$.
Here the two occupied cosets generate a quotient of order two because
their image is symmetric and contains zero. Also
$T+2W\subseteq 2T+W\subseteq 3T$.



### A refinement for four or more summands

Still in the local notation, let $a$ be the number of points of $E$
at the highest level. For every $r\ge4$,
\[
 |rE|\ge\min((4r-1)a,(2r+1)Q/2).
\]
If $L>1$, there are at least three occupied levels strictly between
the extremes. These include zero and two opposite levels, since the
heights generate the integers. The $r+1$ sums of extreme levels
contribute at least $a$ points each. For each of the three interior levels
use one point there and $r-1$ extreme summands. This gives another $r$
levels with at least $a$ points each. Those four families of heights
are disjoint modulo $2L$.

Suppose $L=1$, so $Q=2h$. Identify the lifted group with the product
of the infinite cyclic group and the group of order $h$ at height
zero, by splitting off an element of height one. Write $A,Z$ for the
fibres of $E$ at one and zero, respectively. The negative fibre is
$-A$. Then $A-A$ and $Z$ together generate the finite group, by
considering all linear combinations of height zero. If $2a>h$,
the sum of any two extreme fibres fills a fibre. Every height from
$-r$ to $r$ is reached using $r$ or $r-1$ extreme summands, so all
are full.

Now assume $2a\le h$. Put $P=(A-A)\cup 2Z$, a symmetric generating
set containing zero. The extreme heights $\pm r$ again give at least
$a$ points each. For $0\le k<r$ write $r-k=2j+e$ with $e=0,1$.
The fibre at $k$ contains
\[
 kA+jP+eZ.
\]
If this sum is full we have $h\ge2a$ points. Otherwise take its
stabilizer of size $s$ and let $b,p,z$ be the respective sizes of
the images of $A,P,Z$. We have $bs\ge a$. Kneser gives the bound
$s(1+k(b-1)+j(p-1)+e(z-1))$.

* When $j=0$ we have $e=1$ and $k\ge3$. If $b\ge2$ the bound is
  at least $2bs$. If $b=1$, the image of $Z$ is symmetric, generates,
  contains zero and is proper, so $z\ge3$.
* When $j\ge1$ we have $p\ge\max(3,b)$ by the same properties of $P$
  and the inclusion of a translate of $A$. For $b=1,2$ the bound is
  at least $2bs$, using $k+2j\ge3$ when $b=2$. For $b\ge3$ use
  $s(1+(k+j)(b-1))$. This gives $2bs$ if $k+j\ge3$ and at least
  $5bs/3$ if $k+j=2$.

Including negative heights by symmetry, a loss from $2a$ down to
$5a/3$ occurs at most three times, since $k+j=2$ requires $k\le1$.
This proves the refinement.

In addition, $t\ge d-a$ since at most $a$ extreme pairs were identified.
If $U$ is the preceding bound at $r-1$, then
\[
 |rE|\ge U+\min(Q,(2r+1)(d-a)/3),\qquad
 |rE|\ge U+\min(Q,(2r+1)d/6).
\]
Use both estimates. In the first, combine the decreasing affine bound
in $a$ with the increasing one of the refinement. In the original
notation, with $v=2r+1$ and $z=4r-1$, this gives the extra lower bound
\[
 \min\left(vR,U+2R,\left\lceil
            \frac{z(3U+vx)}{3z+v}\right\rceil\right)
\]
by intersecting the two lines. A bound on the projected sum at
$r-1$ is always a valid choice of $U$.

Returning to the notation of Section 5, the bounds apply whenever
the sums of the indicated length project injectively back to the
original group. Use $x$ in place of the local $d$ and $2R$ as a
lower bound on $Q$. Both substitutions can only decrease the bounds.


### Projecting the lifted words modulo an extreme term

The finite calculation has a further option when it knows that some
normalized lift is injective on the words through radius $k\ge2$.
Return to the original notation $N,E,c,i,d,x$. Denote the set of
lifted directions by $D^*$, of size $x'\ge x$. In this paragraph
fix the kernel size $h$ and maximum height $L$ of a normalized lift
of minimum cost $W=hL$, with $2kW<N$. Choose $y\in D^*$ of height $L$.
The two finite quotients $\Gamma/\langle my\rangle$, $m=1,2$, have
orders $Q_m=mW$. Let $P_1$ be the image of $D^*$ modulo $y$, and
$P_2$ the image of $D^*+y$ modulo $2y$ as in the preceding argument.
They are symmetric, contain zero and generate. For $b\mid h$,
$d\mid b$ put
\[
 z_b=\min\{b,\ d(1+2(\min(c-1,a_b)-i))\}.
\]
This bounds the number of directions at height zero in a subgroup of
that order containing $K$. There is at least one exterior term, and
the other nonprotected terms inside the subgroup account for at most
two $K$-cosets each.

Write $p_{m,r}=|rP_m|$. Decomposing by cosets of the cyclic subgroup
in the lifted group gives for $r\ge2$
\[
 |rD^*|-|(r-1)D^*|\ \ge\
 \max\{p_{2,r},p_{1,r-1}+p_{1,r}\}.
\]
The first estimate was used above. For the second, add $-y,0,y$
to each fibre already present over $(r-1)P_1$. This adds at least
two points to that fibre and each new fibre adds at least one.
The cardinalities of the two projected sets satisfy
\[
 p_{2,1}\ge\max(x-h,\lceil(x+1)/2\rceil),\qquad
 p_{1,1}\ge\max(\lceil x/3\rceil,\lceil(x-z_h)/2\rceil).
\]
For $P_2$ the doubles at the ends account for at most $h$ extra
positions and the image of $y$ has just one preimage in $D^*+y$.
For $P_1$ there are at most three positions and any third requires a
height-zero point.

To bound a proper $rP_m$, $r\ge2$, let its stabilizer have order $s$,
and let $b$ be the size of its intersection with the height kernel.
Both orders are multiples of $d$, $s\mid Q_m$, $b\mid\gcd(h,s)$
and $s/b\mid mL$. Put $p=mLb/s$, the order of the residual height
quotient. If $P_m$ meets $j$ cosets of this stabilizer then
$3\le j\le Q_m/(2s)$ and $j s\ge p_{m,1}$. At most
\[
 u=\min(h/b,j-\min(p-1,2))
\]
of them meet the slice of height zero modulo $mL$. Indeed at least
$\min(p-1,2)$ nonzero height residues occur after projection onto
the height quotient, by symmetry and generation.

For $m=2$ the coset containing the image of $y$ has at most $z_b$
of its $b$ positions at height $L$ occupied. Only the height-zero
slice modulo $2L$ can have two preimages. Thus
\[
 x\le js-b+z_b+u b .
\]
If $s/b$ is odd, the image of $y$ in the quotient of order $Q_m/s$
is a nonzero involution. Then $j=3$ is impossible as above. When
$Q_m/s\equiv2\pmod4$ also exclude odd $j$, since the quotient has
exactly one involution and the symmetric image contains that point
and zero. For $m=1$ any third preimage in a fibre uses an occupied
height-zero position. Of these, at most $z_b$ are in the central
stabilizer coset, giving
\[
 x\le 2js+\min(z_h,(u-1)b+z_b).
\]
These tests need only be necessary. For each admissible case use
$p_{m,r}\ge s(1+r(j-1))$ by Kneser, and take the minimum over the
cases and $Q_m$. Round up to odd cardinalities in odd order.
If $h$ is odd, the order-$2W$ group has just one involution, since
its height kernel is odd and the image of $y$ has order two.
Round the $P_2$ bounds up to even cardinalities in this case.

Starting at $x$, accumulate the indicated increments, also using
the two-sum and higher bounds already proved at the actual cost $W$.
The preceding lower bound on the number of words in the original
group can also be used before adding the next increment. To obtain
a bound after reducing the heights, subtract at most
\[
 h\max(0,2rL+1-N/h)
\]
for collisions within the height range $[-rL,rL]$. This works even
beyond the guaranteed radius of injectivity. Take minima of the
resulting bounds over permitted $(h,L)$ if they are still unknown.
The additional test is used only through radius 12. If this branch assumes that such a lift exists but there is no admissible pair, the branch is impossible.

## 7. Two discrete moment tests

Assume a proposed decrement in Section 2 fails. Write
$\delta=s'-d$, so $\Delta\le\delta-t$. If $\delta=0$ this already
contradicts $\Delta\ge d$. Otherwise require
\[
 0<\delta<b,\qquad b=\min(U-2d,N-U+2d).
\]
Let $Z$ be a smaller side of $X$ (either $X$ or its complement), of
actual size $b'$. Then $|b'-b|\le t$, and for all $y\in D$ we have
$\lambda_Z(y)\le\Delta$. Put
\[
 \xi=b'/N,\quad y_0=\min(1/2,(b+\delta)/N),\quad
 \rho(g)=|Z\cap(Z+g)|/b'.
\]
Thus $0<\xi\le y_0$. This normalization differs from that of Section 3
of [effective.md](effective.md) by a factor $1/\xi$.
Let $a_*$ be the largest absolute value of a nontrivial character sum
over $Z$, divided by $b'$.

A tighter $y_0$ is permissible. If $b=U-2d$, take $y_0=b/N$.
Otherwise one side has actual size $b+t$. For the evaluated radii
with increments $n_r$, the first moment for that side requires
\[
 (b+t)^2\ \ge\ d(b+t)+\sum_r n_r(b+t-r(\delta-t)).
\]
Here $0\le t\le\delta-d$ is a multiple of $d$. Use
$y_0=\min(1/2,(b+t_{\max})/N)$ where $t_{\max}$ is the largest
remaining slack or zero if none remains. Use the bound for $y_0$
on this iteration only, with the word bounds already obtained.

### A variance bound uniform in the unknown size

For any $0\le z(g)\le\rho(g)$, write
$A(p)=(b')^{-1}\sum_g(z(g)-p)_+^2$. Then
\[
 \sum_g z(g)\le b',\qquad
 a_*^2\ge\frac{A(p)-(y_0-p)^2/y_0}{1-y_0}
 \quad(0\le p\le y_0).
 \tag{1}
\]
The first inequality counts ordered pairs. The mean of $\rho$ is
$\xi$ and its variance is at most $a_*^2\xi(1-\xi)$, by Parseval as
in the earlier argument.

Here is a pointwise proof of the part allowing $\xi$ to vary. Write
$y=y_0$ and $p=y\tau$. For $0\le z\le r\le1$ one has
\[
 (1-\xi)(z-y\tau)_+^2\le
     (1-y)(r-\xi\tau)^2 + (y-\xi)r(1-\tau)^2 .
\]
The case $z\le y\tau$ is immediate. Otherwise increase $z$ to $r$.
The right side minus the resulting left side factors as
\[
 (y-\xi)\big((1-r)(r-\tau^2)+\tau^2(1-y)(1-\xi)\big).
\]
For $r\ge\tau^2$ this is nonnegative. For $r<\tau^2$ the expression
in the large parentheses equals
\[
 (r-y\tau)(1+\tau^2-r-y\tau)
       + y\tau(1-\tau)^2 + \tau^2(1-y)(y-\xi)\ge0.
\]
Now average with $r=\rho(g)$, $z=z(g)$. The mean of
$(r-\xi\tau)^2$ equals the variance plus $\xi^2(1-\tau)^2$.
Using the variance bound and dividing by $\xi(1-\xi)>0$ proves (1).
The pointwise and averaging arguments are formalized in
[Moment.lean](Moment.lean). The Fourier identity and both inequalities
are checked in [Autocorrelation.lean](Autocorrelation.lean) and
[Spectrum.lean](Spectrum.lean), for arbitrary actual lower bounds $z$.
The following substitutions still require justification.

### Replacing actual word counts and actual losses

Use the bounds $A_r$ from Sections 5 and 6 for
$1\le r\le\min(64,\lfloor (b-1)/\delta\rfloor)$, stopping once they
reach $N$. If a bound exceeds $N$ there is a contradiction.
In decreasing order of $\rho$ we can assign the first $d$ positions
value 1 since $K$ is a period of $Z$. Assign the next
$n_r=A_r-A_{r-1}$ positions value $1-r\Delta/b'$ for successive
$r=1,2,\ldots$, setting the rest to zero. These are lower bounds
by subadditivity of the boundary under addition. Cardinality lower
bounds on each ball suffice. In fact if $w_j$ is a nonnegative decreasing
list, $F$ is nonnegative and at least $w_j$ on $A_j$ or more positions
for every $j$ through $k$, then
\[
 \sum_g F(g)\ge A_kw_k+\sum_{j<k} A_j(w_j-w_{j+1}).
\]
Indeed after sorting $F$ in decreasing order one may count the indicated
horizontal slices. This applies to either test, including after taking
positive parts and squaring. See `layered_bounds` in [Layers.lean](Layers.lean).

In particular
$\Delta/b'\le\delta/b$ since $b'\ge b-t$ and $0\le t\le\delta<b$.

We want to evaluate both tests (1) with the list of weights
\[
 \underbrace{1,\ldots,1}_{d},
 \qquad 1-r\delta/b\ \text{ repeated }n_r\text{ times for each }r,
 \tag{2}
\]
normalizing the sums by $b$ in place of $b'$. This is valid when
$b'\le b$, in particular if $b=U-2d$. If $b'>b$, put
\[
 u=(b'-b)/b,\qquad a=\Delta/b',\qquad r_0=\delta/b .
\]
The budget gives $a+(1+a)u\le r_0$, since $\Delta+b'-b\le\delta$.
For $j\ge1$ and $w\le1$ this implies
\[
 (1+u)(w-jr_0)_+\le (w-ja)_+ .
\]
Indeed $j(r_0-a)\ge u$. The same inequality holds with both positive
parts squared since $1+u\ge1$. This proves both substitutions, taking
$w=1$ and $w=1-p$ respectively, if the initial $d$ positions are
charged as radius one.

Write $q_1=A_1-d\ge2d$. Keep the full initial $d$ positions in the
first test if $q_1r_0\ge d$. Indeed,
\[
 d+q_1(1-a)-(1+u)(d+q_1(1-r_0))
   \ge u(q_1r_0-d)\ge0 .
\]
In that case keep them in the second test as well if $3r_0\le1$.
Here $w=1-p\in[1/2,1]$, so $0\le w-r_0\le1$ and $w-r_0\ge w^2/2$.
Since $r_0-a\ge u$,
\[
 (w-a)^2-(1+u)(w-r_0)^2
 \ge u(2(w-r_0)-(w-r_0)^2)\ge uw^2/2 .
\]
Multiplication by $q_1$ pays for $udw^2$. This proves the two
normalized comparisons without assuming a fixed side of $X$ throughout
a step. See [Slack.lean](Slack.lean).

### Translates from earlier deletions

There is a further first moment test when $i=0$. Let the term deleted
from the set of size $j$ be $y_j$, for each $j>c$ on this chain, and
put $s_j=U_j-U$. Both $X$ and $X+y_j$ are inside the proper support at
size $j$. Indeed a nonempty proper subset at size $c$ stays nonempty
and proper on including $y_j$. Consequently
$\lambda_X(y_j)\le s_j+t$. The $2(m-c)$ directions $\pm y_j$ are
distinct and lie outside $D$, since the whole starting set is free.

Use the side which had size $b$ at the budget, even if it is no longer
the smaller side. Its actual size is $v=b+\eta t$, with $\eta=-1$
when $b=U-2$ and $\eta=1$ otherwise. Boundaries are unchanged by taking
the complement. Use this test when $A_1=x=2c+1$. We can assign distinct
elements to the first $A_r$ positions inside the nested sets $rD$,
with each assignment extending the previous one. The first $x$ positions
are exactly $D$. For each integer $0\le t<\delta$, count ordered pairs
in the chosen side. With $u=\delta-t$ and $k$ the last evaluated radius
we get
\[
 v^2\ \ge\ v+\sum_{r=1}^k n_r(v-ru)
   +2\sum_{j>c} \big(v-s_j-t-(v-2u)_+\big)_+.
\]
The last sum improves the contribution of each older direction, for
which at most $(v-2u)_+$ could have been counted. If every such $t$
is impossible, the proposed decrement is justified. Larger slacks are
already ruled out by $\Delta\ge1$.

### Obtaining a contradiction or a stronger word bound

If the sum of weights exceeds $b$, the first test gives a contradiction.
Otherwise choose any $p\in[0,y_0]$ and use (1), with the replacements,
to get a rational lower bound $\mu$ for $b^2a_*^2$.
For efficiency the verifier looks for $p$ by trying an initial segment
of the decreasing list (2) as the set above the cutoff and solving
$\sum(z-p)_+=b(1-p/y_0)$ for that segment. It checks the range and
recomputes the positive parts. Optimality is immaterial.

When $\mu>\delta^2$, a maximizing character $\chi$ has
\[
 |\sin(\pi t_y/q_0)|\le \Delta/(b'a_*)\le \delta/\sqrt{\mu}<1
 \qquad (y\in D)
\]
by differencing, with $q_0$ its order and $t_y$ its least signed
residues. The normalization in Section 3 of
[effective.md](effective.md) gives a lift with
$L/q\le\max_y |t_y|/q_0<1/2$. This is impossible if $2R\ge N$,
or if $\mu\sin^2(\pi R/N)>\delta^2$ when $2R<N$, since
$L/q=hL/N\ge R/N$. Otherwise any integer $k\ge2$ with
$\mu\sin^2(\pi/(2k))>\delta^2$ gives $2kL<q$.
The sums of up to $k$ lifted directions project injectively by their
height range. Recompute the bounds of Sections 5 and 6 through this
radius and repeat, starting with injectivity through one position.

See [Signal.lean](Signal.lean) for a formal version of this implication.
The theorem `layer_radius` takes lower bounds for the cumulative word counts,
a density bound and explicit numerical inequalities, and produces
a normalized lift with equality of word counts through the indicated
radius. The seventh-degree phase estimate used in the test is proved in
[Sine.lean](Sine.lean).

One may also split into cases on the least lift cost. If the current
lower bound on that cost has been rounded up to $H$ and
$k=\lfloor(N-1)/(2H)\rfloor\ge2$, consider first the case where a lift
exists and its minimum cost is below $N/(2k)$. A normalized minimum
lift already gives injectivity through $k$, so one may begin the
moment test at this radius, truncated to 64 if necessary. If the test
rules out this case, increase the cost bound to $\lceil N/(2k)\rceil$,
round up again and restart the original test. In this branch there is
still no assumption of the existence of a lift. The lower bound has
strictly increased. Thus these case distinctions always terminate.

### Distinguishing the large Fourier coefficients

Here is an additional test within a case where a normalized lift of
minimum cost is known to exist. Suppose its cost $W$ satisfies
$R\le W\le H_0$ and let $\psi$ be its character of order $q$. Thus
$\psi$ has real phases $\ell_y/q$ on $D$, with
$\max_{y\in D}|\ell_y/q|=W/N<1/2$, and the pairs $(y,\ell_y)$ generate
the full group of pairs of Section 2.

For a nontrivial character $\chi$, choose signed phases
$\alpha_y\in[-1/2,1/2]$ on $D$ and put $u=\max|\alpha_y|$.
If $u<1/2$, consider the points $(\ell_y/q,\alpha_y)$. Either

1. they are on a line through the origin, in which case
   $\chi=\psi^j$ and $u=|j|W/N$ for a nonzero integer $j$, or
2. $x\le10Wu$.

For the first assertion write $\alpha_y=\tau\ell_y/q$. Since
$(0,q)$ is an integer combination of the lifted directions, evaluation
on its first coordinate gives $\tau\in\mathbb Z$. The directions
generate the group. For the second assertion, write $s$ for the
order of the common kernel of both characters. These points belong
to the inverse image in $\mathbb R^2$ of the joint image in
$(\mathbb R/\mathbb Z)^2$. This lattice has covolume $s/N$ by
counting its cosets of $\mathbb Z^2$. Let $l$ be the number of
distinct points. We have $l\ge |D|/s$ and $l\ge5$ by symmetry and
noncollinearity. The origin is in the interior of their convex hull.
Triangulate using all the points. There are at least $l-1$
triangles, since one can first join the origin to the consecutive
boundary points, and then insert each other interior point, subdividing
triangles. Each triangle has area at least $s/(2N)$ by the determinant
formula. The containing rectangle has area $4Wu/N$. Thus
$(l-1)s\le8Wu$, and $x\le ls\le10Wu$.

For each nontrivial character write
\[
 v_\chi=\left|\sum_{z\in Z}\chi(z)\right|^2/\Delta^2,\qquad
 Q_0=b(N-b)/\delta^2 .
\]
By Parseval
$\sum v_\chi=b'(N-b')/\Delta^2\ge Q_0$, since both $b'/b$
and $(N-b')/(N-b)$ are at least $(\delta-t)/\delta$.
The variance argument in (1) actually gives
\[
 \frac{\sum v_\chi^2}{\sum v_\chi}\ \ge\ \frac{\mu}{\delta^2}.
\]
Indeed in (1) one can use the exact ratio of the sum of fourth powers
to the sum of second powers over nontrivial character sums, normalized
by $(b')^2$, in place of the squared maximum $a_*^2$. This follows
from Parseval before bounding each squared modulus by the maximum.
Then use $b'/\Delta\ge b/\delta$.

By differencing, $v_\chi\le1/\sin^2(\pi u)$. Put
\[
 B=\csc^2(\pi \min(1/2,x/(10H_0))),\qquad
 A_j=\csc^2(\pi jR/N)\quad (1\le j<N/(2R)).
\]
All but the aligned powers in case 1 satisfy $v_\chi\le B$,
including any character with $u=1/2$. The exceptions of each absolute
index $j$ number at most two, and satisfy $v_\chi\le A_j$. It follows
by summing $v_\chi(v_\chi-B)$ that
\[
 \frac{\mu}{\delta^2}
 \ \le\ B+\frac{2}{Q_0}\sum_j A_j(A_j-B)_+ .
\]
For the finite check one may increase each $A_j$ and $B$ to a rational
upper bound before performing the argument. In the cost split above
take $H_0=\lfloor(N-1)/(2k)\rfloor$.

### Counting allowed phases in a fixed lift

We can increase the lower bound $\min(1/2,x/(10H_0))$ on $u$ for
the non-aligned characters. Try each kernel size $h$ and height
$L$ permitted by the order, exponent, $K$, and $R\le W=hL\le H_0$.
It suffices to lower bound $u$ under $u<1/4$. Write $n$ for the
lower bound $\max(1,c-a_h)$ on the number of positive terms.
For the following count use the $2n$ or more signed directions at
nonzero height supplied by those terms.

Choose a direction lifted to $z=(y,L)$ of maximum height. Define
a character on the lifted group by the phases
\[
 \theta(g,j)=\arg(\chi(g))/(2\pi)-j\alpha_y/L\pmod1 .
\]
It annihilates $z$ and thus descends to the quotient of order $W$.
It is nontrivial, since otherwise $\alpha_g=j\alpha_y/L$ for all
lifted directions, using $2u<1$. Let its order be $m\mid W$ and
its order on the height-zero kernel be $r\mid\gcd(h,m)$.
The remaining quotient by this kernel has order $L$, so $(m/r)\mid L$.

* At each positive height the allowed phases of $\chi$ come from
  $r$ equally spaced points, each occurring $h/r$ times. Thus
  $n\le (W/r)(1+\lfloor 2ur\rfloor)$.
* Modulo $z$ each residue has at most two of the selected signed
  directions, by the range of heights and the exclusion of height zero.
  Every occupied residue has $\|\theta\|\le 2u$, using distance
  to the nearest integer. A residue occupied twice has
  $\|\theta\|\le u$. Indeed the two corrected phases before reduction
  modulo one have absolute value at most $2u<1/2$ and must coincide.
  The two heights have opposite signs, so the common value is a convex
  combination of the original signed phases. As each phase of $\theta$
  occurs $W/m$ times, we obtain
  \[
  n\ \le\ (W/m)(1+\lfloor 2um\rfloor+\lfloor um\rfloor).
  \]

For each possible $m,r$ put $j=\lfloor 2um\rfloor$. We have $j\ge1$
since otherwise the lifted directions would all have $\theta=0$.
The two tests give
\[
 j\ge \frac{m}{r}\left(\left\lceil\frac{rn}W\right\rceil-1\right),
 \qquad
 j\ge \left\lceil\frac{2(\lceil mn/W\rceil-1)}3\right\rceil.
\]
Use these integer lower bounds on $j$ to bound $u\ge j/(2m)$.
Take the minimum over the possible parameters and $1/4$, then the
maximum with the preceding area bound. The resulting value may replace
the angle fraction in $B$.


### A separate test at an exact lift cost

The same calculation can be performed separately for each possible
pair $h,L$ in a minimum-cost case of the split above. Use the actual
$W=hL$ as the lower bound on all costs. Use this pair for the
two projections in Section 6, for the area bound and for the aligned
powers. A contradiction is needed for **every** permitted pair.

For $i=0$, one more count sharpens the bound for non-aligned
characters. Keep the notation $r,m$ from the preceding phase test.
Put $b=h/r$ and $f(b)=\min(b,1+2a_b)$. At height zero the value
one of $\chi$ is attained on a subgroup of size $b$ and thus on at
most $f(b)$ directions. Each other phase occurs at most $b$ times.
With $j=\lfloor 2um\rfloor$ there are therefore at most
\[
 z=\min\{f(h),f(b)+2b\lfloor rj/(2m)\rfloor\}
\]
directions at height zero. Here $\lfloor ur\rfloor=\lfloor rj/(2m)\rfloor$
as $r\mid m$. Thus $2c+1-z$ is a lower bound on the total number
at nonzero height. Test each possible $j\ge1$ with $j/(2m)<1/4$.
Only retain it if
\[
 2\min\{(W/r)(1+\lfloor rj/m\rfloor),
         (W/m)(1+j+\lfloor j/2\rfloor)\}+z\ge 2c+1
\]
and both counts inside the minimum are positive. This is the earlier
count with the refined kernel bound. Use the minimum of $1/4$ and
the retained lower bounds $j/(2m)$, again allowing an improvement by
the area bound.

All sine comparisons use the rational lower bound at $0<x\le1/2$
\[
 \sin(\pi x)>v-v^3/6+v^5/120-v^7/5040>0,\qquad
 v=3141592x/10^6 .
\]
This follows by monotonicity and the alternating Taylor series.
For the bound on $\pi$ one may use Machin's formula
$\pi=16\arctan(1/5)-4\arctan(1/239)$ with terms through
$-1/(11\cdot5^{11})$ in the first arctangent and $1/239$ in the second.

## 8. Reading the check

[descent.json.gz](descent.json.gz) has four lists.

* `claims` records the ordinary triples of the introduction.
* `anchors` records the conditional quadruples.
* `rectangles` records `[c,h,i,L,B]`. Section 3 proves each for all allowed counts.
* `paths` records `[N,m,E,i,U,steps]` or `[N,m,E,0,N,b,steps]` for
  a path using the initial deletions. Its steps are rows of Sections
  1 and 2. A missing branch fails verification unless the immediate
  tests of Section 1 already suffice. Every path must be used.
  Every descent terminates since each deletion reduces the number
  of positions.

The verifier reads the independently checked [projection table](projection.json).
For each type it checks whether some ordinary claim of the right order
with a compatible exponent bound excludes at or below the required cardinality.
Where both this and the projection test fail, it requires a matching conditional
claim and constructs a job for the actual group in [cubes.py](cubes.py).
It verifies these jobs by recomputation. The generation of `descent.json.gz`
is optional because the file is checked as a certificate. To regenerate
and compare it, use

```sh
mkdir -p .local
python3 -B descent.py --output .local/candidate-descent.json
gzip -dc descent.json.gz | cmp .local/candidate-descent.json -
```
