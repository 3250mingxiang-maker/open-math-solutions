# A finite prime-kernel test with an arbitrary small quotient

This supplement gives extra checks of the direct interval. It requires
only [projection.md, Sections 2, 3 and 8](projection.md) and elementary
integer arithmetic. [The checker](quotient_exact.cpp) treats an unsuccessful
score test or a work limit as inconclusive.

Let $G$ have a subgroup $H$ of odd prime order $p$, and put $Q=G/H$.
If $p$ divides a displayed cyclic factor, divide that factor by $p$
and discard a resulting factor one. This realizes a valid quotient,
even when the two orders have a common prime divisor. The coordinates
of $Q$ need not be in invariant-factor order.

Suppose a free set of $m$ terms exists. Write $z$ for the number over
zero, $b_y$ for the number over each nonzero $y\in Q[2]$, and $B$
for the set of those $y$ with $b_y>0$. Put
\[
 J=\langle B\rangle,\qquad
 W_0=T_z+\sum_{y\in B}T_{b_y-1}.
\]
Here $z\le(p-1)/2$. We have $W_0\le p-1$ by the signed-row
bound. Every point of $J$ has at least $1+W_0$ sums in its fibre from
these rows. Indeed fix one expression for that point as a sum of
a subset of $B$. Prescribe odd counts at those rows and even counts
at the others. In each row either the lift of order two is available
for parity correction, or the opposite-parity lemma gives the odd
bound and the signed grid gives the even bound. The zero row is
unrestricted. Add the fibre supports by Cauchy–Davenport.
This step uses no independence assumption on $B$.

For each remaining sign class choose a representative $x$. Negate the
terms above $-x$, marking the changed positions. The $a_x$ oriented
positions at $x$ are distinct, so $0\le a_x\le p$. A count vector
$r$ with $0\le r_x\le a_x$ has ordinary score
$F(r)=\sum_x r_x(a_x-r_x)$. At the marked target $w\in Q$ consider
all such vectors with $w-\sum_x r_x x\in J$. By the grid proof in
Section 3 the marked vector has $W_0+F(r)\le p-1$. Every *different*
vector has $W_0+F(r)\le p-2$, because otherwise the prescribed
parities and the restricted row sums fill the fibre, contradicting
uniqueness. Thus to exclude the set it suffices to show at every
attainable target that the maximum is at least $p$, or is $p-1$ with
two different maximizing vectors. For a fixed vector and target
the correction in $J$ is unique. Different expressions for that
correction never count as different vectors.

## Enumeration and independent checks

1. Try every subset $B$, every $z$ through the indicated bound and
   every feasible total $s$ over $B$. For $B$ empty require $s=0$.
   For fixed $s$ and $|B|$ the sum of $T_{b_y-1}$ is minimized by
   balancing the positive row sizes. Moving one unit from a size at
   least two greater to the smaller strictly reduces the cost. Group
   cases by $m-z-s$ and the actual subgroup $J$, retaining the smallest
   base score. This can only weaken the test. Discarding a base score
   at least $p$ is justified before any ordinary-row calculation.
2. Enumerate ordered ordinary row sizes of the required total. A row
   of size $a$ has all counts from $0$ to $a$. For each residue store
   $2M+\tau$ where $M$ is the best score so far, including the base,
   and $\tau=1$ if at least two vectors attain it. Start once at
   each residue of $J$. Unreachable entries stay negative until
   reached. Extending by count $r$ shifts the residue by $rx$ and
   adds $2r(a-r)$. Pooling distinct count choices takes the larger
   code and sets its low bit when equal. A tied code beats a unique
   code for the same numerical score. Every update uses the previous
   row only.
3. If all current residues are reached, one may close the subtree
   early. For any completion, choose a single central count in every
   remaining row. This translates the entire table and adds
   $\sum\lfloor a^2/4\rfloor$ to each score, preserving existing
   ties. Its minimum at fixed total is attained by balanced sizes
   since the successive differences are nondecreasing. Stop only
   when the smallest boosted code is at least $2p-1$.
4. At a leaf apply the same threshold to each reachable entry. The
   sentinel $-10000$ cannot pass by the shortcut since $m\le32$
   and $2\lfloor m^2/4\rfloor\le512$. The span uses unsigned
   32-bit masks, the loop counters are 64-bit, and all coordinate
   products are at most 32.

Run `python3 -B verify_quotients.py` for the selected instances and
small controls. A separate literal count-vector enumeration verifies
the decision on small quotients. The full CPU replay in [the guide](README.md)
can be used without this supplement.
