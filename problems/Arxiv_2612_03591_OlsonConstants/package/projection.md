# Projecting onto cosets of a subgroup of prime order

This is an independent argument for many of the intermediate orders. Sections 1–3 include the proofs behind the field, doubled field and order-$3p$ results formalized in Lean. Sections 4–7 are paper arguments. The numerical test is (10) in Section 7. Throughout, “free” means zero-sum-free, $S$ includes the empty sum, and $T_d=d(d+1)/2$, including $T_{-1}=0$.

## 1. Two polynomial grid facts

Let $\mathcal S=\prod_i S_i$ be a finite product of nonempty finite sets in a field. Write $d=\sum_i(|S_i|-1)$. If a polynomial $F$ is nonzero at just one point $w$ of this product, then $\deg F\ge d$. Indeed,
\[
 L=\prod_i \prod_{s\in S_i\setminus\{w_i\}}(X_i-s)
\]
is also nonzero precisely there. If $\deg F<d$, the polynomial $F(w)L-L(w)F$ vanishes on the grid yet has a nonzero coefficient of the degree-$d$ monomial $\prod_i X_i^{|S_i|-1}$. This contradicts the Combinatorial Nullstellensatz.

Suppose $\deg F\le d$ and $F$ is nonzero exactly once as above. If $G$ agrees with $F$ in degrees $\ge d$, it cannot vanish on a grid $\prod_i T_i$ with $|T_i|=|S_i|$. If it did, grid division gives
\[
 G=\sum_i H_i\prod_{t\in T_i}(X_i-t),\qquad \deg H_i+|T_i|\le d
\]
for the nonzero multipliers. This is Alon's grid ideal theorem, or one may divide successively by the monic univariate polynomials and use interpolation for the remainder. Replacing $T_i$ by $S_i$ gives a polynomial $G'$ vanishing on $\mathcal S$, with $\deg(F-G')<d$. The unique point bound applied to $F-G'$ is a contradiction. When $d=0$, agreement means equality of constants.

These arguments are in [Grid.lean](Grid.lean) and [GridShift.lean](GridShift.lean). See N. Alon, [Combinatorial Nullstellensatz](https://doi.org/10.1017/S0963548398003411), *Combin. Probab. Comput.* **8** (1999), 7–29, Theorems 1.1 and 1.2.

## 2. Signed rows and parity

Work over a finite field of odd characteristic. In each row $R$ list $d_R$ nonzero weights $w_i$ with no two equal up to sign within the row. Take the side at position $i$ to consist of all $-w_j$ in the row and all $w_j$ with $j\ge i$ in the row. Form
\[
 V(X)=\prod_R\prod_{i<j\in R}(X_i^2-X_j^2).
\]
Where it does not vanish, the variables in each row give a signed permutation. The all-positive choice forces the identity by working from the last position back. A row required to have an even number of negative signs contributes a further factor $E_R=\prod_{i\in R}X_i+\prod_{i\in R}w_i$. Here “positive” refers to the chosen weights, irrespective of their field values.

Write $\sigma=\sum_i w_i$. Let $D$ be the set of sums of all nonempty selections of the weights satisfying the parity restrictions. If zero is absent from $D$, the following polynomial is nonzero precisely at the all-positive point:
\[
 V(X)\prod_{\text{even rows }R}E_R
       \prod_{s\in D}\left(\sum_i X_i-\sigma+2s\right).                    \tag{1}
\]
Indeed the negative positions specify the selected weights, with each weight used at most once. The sum of side lengths minus one per coordinate in a row of size $d$ is $d^2+\binom d2$, and the collision factors there cost $2\binom d2$ degrees. By Section 1,
\[
 |D|\ge \sum_{\text{unrestricted }R} T_{d_R}
             +\sum_{\text{even }R} T_{d_R-1}.                             \tag{2}
\]
This counts distinct values and uses no factorials in the field.

For a free $m$-set in the additive group of a field $F$ of odd order, a single unrestricted row gives $T_m<|F|$. For a free set in $C_2\times F$, split into rows by the first coordinate. If $(1,0)$ is absent, take an unrestricted row of size $a$ and an even row of size $b$ from the two parts. Opposite weights in any one row would sum to zero in the group, so the hypotheses hold. We have
\[
 4(T_a+T_{b-1})=m^2+(a-b+1)^2-1.
\]
If $(1,0)$ is present, remove it and take both remaining rows unrestricted. Every selection summing to zero in $F$ could be repaired in $C_2$ using the removed term if needed. Now $a+b=m-1$ and
\[
 4(T_a+T_b)=m^2+(a-b)^2-1 .
\]
Thus $m^2\le4|F|-3$. In the odd case $1,\ldots,m$ witness the required cyclic lower bound. In the even case use the two-lift construction in [solution.md](solution.md). This proves both assertions for these families. See [SignedGrid.lean](SignedGrid.lean), [PolynomialBound.lean](PolynomialBound.lean), [FieldOlson.lean](FieldOlson.lean) and [Transfer.lean](Transfer.lean).

## 3. An order-$p$ kernel and marked counts

Let $|G|=hp$, $p$ an odd prime. Fix a subgroup $H$ of order $p$, identified additively with $\mathbb F_p$, and put $Q=G/H$, $V=Q[2]$ including zero. Above $x\in V$ there is a unique lift $e_x$ killed by two, since doubling is invertible on $H$. For a free set $A$ take $a$ terms above zero and $b_x$ terms above $x$ for $0\ne x\in V$. The terms in each such row have the form $e_x+w_i$. When $e_x$ is present, remove it for parity repair and use an unrestricted row of the remaining weights. Otherwise require that row to be even. The zero row is unrestricted. By (2), the number of subset sums in $H$ obtained this way, including zero, is at least $1+W_0$ where
\[
 W_0=T_a+\sum_{0\ne x\in V}T_{b_x-1}.                                    \tag{3}
\]

For each pair $\{x,-x\}$ outside $V$ choose the orientation $x$. Negate all terms above $-x$ and mark them. Let $n_x$ be the resulting size of row $x$, $t_x$ the number marked, and $z=\sum_x t_x x$. The terms in one resulting row are distinct, since the initial set contained no opposite pair. In this new list the sum of the marked positions has a unique representation. Any other representation, after toggling the marked positions, would give a nonempty zero sum in the original set.

For each count vector $0\le r_x\le n_x$ with $\sum_x r_x x=z$ put $W(r)=W_0+\sum_x r_x(n_x-r_x)$. We claim
\[
 W(t)\le p-1,\qquad W(r)\le p-2\quad(r\ne t).                              \tag{4}
\]

For the first bound combine the signed grid from Section 2 with ordinary grids for the oriented rows. In each oriented row subtract a common lift of $x$ to obtain distinct offsets $u_1,\ldots,u_n$ in $H$, with the marked offsets first. Use $t=t_x$ variables whose respective sides are $\{u_i,\ldots,u_n\}$, $1\le i\le t$. Multiply by the ordinary Vandermonde $\prod_{i<j}(X_i-X_j)$ on these variables. Nonvanishing forces distinct offsets, and only one assignment gives the marked set, again by reverse order. The grid degree bound minus the Vandermonde degree is $t(n-t)$.

In the combined grid retain the signed collision and parity factors and all the ordinary Vandermondes. Multiply by $1-Z^{p-1}$ where $Z$ is the affine linear form
\[
 \frac{\sigma-\sum_{\rm signed} X_i}{2}
       +\sum_{\rm ordinary} X_i-\sum_{\rm marked}u_i .
\]
Here $\sigma$ is the sum of the signed-row weights. Wherever the other factors survive, $Z$ gives the difference in $H$ between a represented sum (after parity repair) and the marked sum. Uniqueness forces the positive and marked point, and the polynomial is nonzero there. Section 1 proves $W(t)\le p-1$.

For the other bound the distinct $r_x$-term sums in each ordinary row have at least $\min(p,1+r_x(n_x-r_x))$ values by the Dias da Silva–Hamidoune theorem. Adding all these and the repaired sums by Cauchy–Davenport gives at least $\min(p,1+W(r))$ values above $z$. For $r\ne t$ one must miss the marked sum. This proves (4).

For completeness here are grid proofs of the two prime-field bounds used in that last step.

* For two nonempty subsets $B,C$ of $\mathbb F_p$, if $|B+C|=s<\min(p,|B|+|C|-1)$, choose $i\le |B|-1$, $j\le |C|-1$ with $i+j=s$. The polynomial $\prod_{a\in B+C}(X+Y-a)$ vanishes on the product but has nonzero coefficient $\binom{s}{i}$ at $X^iY^j$ since $s<p$. Alon's theorem on subsets of sizes $i+1,j+1$ gives the contradiction.
* For $0<r\le n\le p$ suppose the set of distinct $r$-term sums of $n$ distinct offsets has size $s<p$ and $s\le r(n-r)$. Choose strictly increasing $0\le d_1<\dots<d_r<n$ with sum $\binom r2+s$. This is possible by starting at $0,\dots,r-1$ and adding up to $n-r$ to each entry, filling from the right. On the grid $\{0,\dots,d_i\}$ take the Vandermonde times
\[
 \prod_{k=0}^{s-1}\left(\sum X_i-\binom r2-k\right).
\]
  For distinct entries their **integer** sum lies between $\binom r2$ and $\binom r2+s$. Equality at the top requires all entries maximal and gives nonvanishing since $s<p$. Thus there is just one nonzero point and the degree equals the grid bound. Replace the linear cuts by the actual $s$ values and the sides by arbitrary subsets of the offsets of sizes $d_i+1$. The highest degree part is unchanged. Section 1 contradicts vanishing on this second grid. The case $r=0$ is immediate.

The ordinary grid, marked variant and second bullet are in [OrdinaryGrid.lean](OrdinaryGrid.lean) and [Restricted.lean](Restricted.lean). For one oriented row and a zero row, [ProjectedRow.lean](ProjectedRow.lean) and [Triple.lean](Triple.lean) specialize the argument to prove both targets for every group of order $3p$ with $p$ odd prime. The marked case there uses the unique-sum inequality on the two rows.


## 4. Joint parities with a choice of signs

Write $v=|V|=2^q$. The lifts $e_x$ for $x\in V$ are additive by uniqueness. Let $D$ be the set of $x$ for which $e_x$ is in the original free set, $d=|D|$. These vectors are independent since summing a dependent subset would give a zero sum of lifts. Remove those terms and let $a_x$ be the remaining row sizes above $x\in V$. These are signed rows of nonzero weights in $H$. If a selection from the remaining rows has projected sum in $\langle D\rangle$, it can be repaired uniquely using the removed terms. Its sum after repair is the sum of its selected weights in $H$.

Choose a sign character $\phi$ of $V$ taking value $-1$ at every element of $D$, by extending that independent set to a basis. Define $u(x)=1$ on $D$ and $u(x)=\phi(x)$ elsewhere. For each sign character $\chi$ trivial on $D$, use
\[
 U_\chi=\{x:u(x)\chi(x)=-1\}.
\]
The negative set of $\phi\chi$ has size zero or $v/2$, and contains $D$. Consequently $|U_\chi|+d\le\lfloor v/2\rfloor$.

In place of the separate parity factors use the polynomial
\[
 \sum_{\chi:\,\chi(D)=1}\ \prod_{x\in U_\chi}\ \prod_{i\text{ above }x} X_i/w_i ,
\]
where the condition on $\chi$ means $\chi(x)=1$ for all $x\in D$. When the collision factors are nonzero, each monomial is the product of $u(x)$ over the negative selections times the character of their projected sum. By orthogonality the polynomial vanishes unless repair is possible. At the all-positive point its value is the number of allowed characters, a power of two and hence nonzero in the field. The degree is at most
\[
 C=\max_\chi\sum_{x\in U_\chi}a_x.
\]
Thus (3) and both uses of $W_0$ in (4) remain valid with
\[
 W_0=\sum_{x\in V}T_{a_x}-C.                                               \tag{5}
\]
For the assertion about (3), take the nonempty repaired sums as forbidden values in Section 2. A nonempty choice of the removed terms alone cannot project to zero, so the empty choice is unique.

For an integer $\ell\ge1$, write $m_0=d+\sum a_x$. Then
\[
 2W_0\ \ge\ 2\ell m_0-v\ell^2-c_q\ell,\qquad
 c_0=-1,\quad c_q=0\quad(q\ge1).                                         \tag{6}
\]
Indeed $2T_a\ge2\ell a-\ell^2+\ell$ and $2(T_a-a)\ge2\ell a-\ell^2-\ell$ by integrality. The total linear surplus over $2\ell m_0-v\ell^2$ is at least $(v-2|U_\chi|-2d)\ell$. This explains the choice of $\phi$ before summing the characters.

### Binary groups times a field

When $G=V\times F$ for any finite field $F$ of odd order, Section 4 works directly over $F$, with all rows signed. In this case $m_0=m$ and
\[
 2\ell m - v\ell^2 \le 2|F|-2
\]
for every integer $\ell\ge1$. For $v=4,8$ take a nearest integer to $m/v$, permitting $\ell=0$ by the trivial inequality. The left side is at least $m^2/v-v/4$. This proves $m^2<2v|F|$ for $v=4$, and $m^2\le 2v|F|$ for $v=8$. In the latter case equality would require $m$ divisible by four and $|F|=(m/4)^2$. If $|F|$ is a square this rounding argument alone can leave equality. For an odd prime field equality is impossible. For the strict inequalities the even-order witness then proves Subocz as well.


## 5. A bound on imbalances in the paired rows

Use $i$ to index the $u=(h-v)/2$ pairs outside $V$. Consider any sizes $n_i\ge0$ and any attainable target $z$ in $Q$. Maximize $\sum_i r_i(n_i-r_i)$ over the choices $0\le r_i\le n_i$ with $\sum_i r_i x_i=z$. A *tie* means that two different count vectors attain this maximum. Write
\[
 l_i=\min(r_i,n_i-r_i),\quad b_i=|n_i-2r_i|,\qquad
 \delta_i=\ell n_i-\ell^2-r_i(n_i-r_i)=(\ell-l_i)(l_i+b_i-\ell).
\]
The following argument concerns the maximizing count vectors, regardless of whether any come from the marked subset. Take a maximizer with $\sum b_i^3$ maximal among maximizers. Orient $y_i=\pm x_i$ so that a move of $t_i$ steps in the direction $y_i$ has gain $t_i(b_i-t_i)$ for $-l_i\le t_i\le l_i+b_i$. The direction is arbitrary at balance. No move with $\sum t_i y_i=0$ can give positive total gain.

### Counting residues

Let $P$ be the sequence with $b_i-1$ copies of $y_i$ for every $b_i\ge2$. It is free as a sequence, since every nonempty subsequence gives positive gain. Write
\[
 d'=\sum_{b_i\ge2} b_i,\quad k'=\#\{i:b_i\ge2\},\quad s=\#\{i:b_i=1\},
 \qquad c_j=\#\{i:b_i=j,\ l_i\ge1\}\quad(j=0,1,2).
\]
Let $a$ count the rows with $b_i\ge2$ and $b_i=\operatorname{ord}(y_i)$. Such a row has $b_i\ge3$ and witnesses a tie by moving the full $b_i$ steps. Consider the following additional residues alongside $S(P)$.

* For $b_i\ge1$ take $-y_i$. If it is represented in $S(P)$, adjoin a step in row $i$. Any partially used row would give positive gain. Thus the original selection consists of exactly $b_i-1$ copies from row $i$ and $b_i y_i=0$. Freeness of $P$ forces $b_i=\operatorname{ord}(y_i)$.
* For $b_i=0$, $l_i\ge1$ take both signs. Neither can occur in $S(P)$, since correction costs one and a selection of gain one is a single copy from a different pair.
* For $b_i=1$, $l_i\ge1$ take also $y_i$. A representation in $S(P)$ has gain at most two by correction with $t_i=-1$. A singleton is impossible. If two rows of imbalance two are used once each, the correction changes their imbalances to zero and the imbalance one to three. This preserves total gain and increases the sum of cubes by $27-1-16$, contrary to the choice of maximizer. The only remaining case is **two copies from one row of imbalance three**, giving $y_i=2y_j$ for such a row $j$. This is a tie. Each such $j$ accounts for at most one extra residue and is not counted by $a$, because $2y_j=-y_j$ if its order is three.

Let $r$ count the overlaps in the last bullet and $A=a+r$. All the additional residues are distinct since their pairs are distinct. We have $A$ distinct rows of imbalance at least three, and $A>0$ implies a tie.

From each of these $A$ rows reserve two copies in $P$, and from each of the $c_2$ rows reserve one. Form $e=\min(\lfloor(2A+c_2)/2\rfloor,2A+c_2-2)$ disjoint pairs of unequal terms if $A>0$, or $e=\lfloor c_2/2\rfloor$ if $A=0$. This is possible by arranging the reserved terms with equal terms adjacent and pairing across the two halves when the length is at least four. At length three use a pair of unequal terms. At length two in one row use no pair.

Each pair contributes three to the support beyond the empty sum, and each remaining singleton contributes one. The unique-zero sumset inequality from [solution.md](solution.md) applies to the blocks even for a free sequence. Thus $|S(P)|\ge1+d'-k'+e$. Counting the extra residues gives
\[
 d'+s+2c_0+c_1\le h-J,\qquad J=1+e-A\ge\lceil c_2/2\rceil.                  \tag{7}
\]
If there is no tie, $J=1+\lfloor c_2/2\rfloor$.

### Charging the losses

Let $Z$ count the rows with $l_i=0$, and $B$ those with $l_i\ge1$, $b_i\ge3$. For $\ell\ge2$ we have
\[
 \sum_i\delta_i\ \le\
 \ell\big(v-J-(\ell-2)Z\big)+c_2-(\ell-2)B .                                \tag{8}
\]
To see this, charge a row $b_i$ slots in (7), except that a row with $l_i\ge1$ is charged at least two slots, thus $\max(2,b_i)$. Subtract two slots per row and multiply by $\ell$. For $l_i=0$ the actual loss is $\ell(b_i-2)-\ell(\ell-2)$. For $l_i\ge1$ and $b_i\le2$ it is at most $\lfloor b_i^2/4\rfloor$. For $l_i\ge1$ and $b_i\ge3$ it is at most $\ell(b_i-2)-(\ell-2)$. Indeed at $b_i=3$ the maximum is two, and each increment increases the loss by at most $\ell-1$. This proves (8).

Three useful consequences are as follows.

1. At $\ell=1$, $\sum\delta_i\le (h+v)/2$, with a tie required for equality. The loss is $b_i-1$ on $l_i=0$ and nonpositive elsewhere. Charge one less than the number of slots and use (7).
2. At $\ell=2$, $\sum\delta_i\le 2v$, with a tie required for equality, directly by (8).
3. At $\ell\ge3$, if at least $k\ge1$ rows have $n_i<2$, then
\[
 \sum\delta_i\le\ell\big(v-(\ell-2)k\big)
\]
with a tie required at equality. If $v\le2$ the loss is at most two, with a tie required at two. To check the last refinement the only issue is $v=2$, $\ell=3$, $Z=k=1$. With no tie, $3J-c_2\ge2$. With a tie, either $J>0$ and $3J-c_2\ge1$, or $A>0$. In the latter case at least one imbalance is at least three and its row has $l_i\ge1$, since the sole row with $l_i=0$ has $n_i<2$. Thus $B\ge1$.

The case $u=0$ always has zero total loss.


## 6. Reaching the target near the centre

Here $\ell\ge3$. In each row start at either nearest integer to $n_i/2$. The initial negative of the loss is
\[
 P_0=\sum_i\left\lfloor (n_i-2\ell)^2/4\right\rfloor\ge0 .
\]
Moving one step from the centre costs one on an even row. On an odd row one can switch centres for free or take the opposite step for cost two if available. Both directions are available for $n_i\ge2$. Let $y$ be the residual target, equal to $z$ minus the projected sum at the chosen centres.

### Some short rows

If exactly $k\ge1$ rows have $n_i<2$, then $P_0\ge k\ell(\ell-1)$. Consider zero and both signs of each other row. This set has size $h+1-v-2k$. When
\[
 h+2>3v+4k,                                                                \tag{9}
\]
it meets its reflection about $y$ (the image under $x\mapsto y-x$) in more than $v$ points. At most $v$ of these points solve $2x=y$. For $y\ne0$ a remaining representation uses one or two different rows, costing at most four. Thus the loss is nonpositive. If (9) fails use (8) with at least $\max(1,\lceil(h+2-3v)/4\rceil)$ short rows.

### No short rows

Assume $h>v$ and all $n_i\ge2$. If $y\notin V$, a single step costs at most two. If $0\ne y\in V$ and there is an odd row, switch its centre to make the residual target lie outside $V$. Then a single step still suffices. If all rows are even and $0\ne y\in V$, write $y=x+(y-x)$ with $x$ outside $V$. Both summands are outside $V$, and there are $h-v$ ordered choices. At most $v$ are loops $2x=y$. With a nonloop the cost is two.

If $h=2v$ and only loops are available, use two steps in the same row of even size at least four for cost four, with either sign. If every row has size two, just use an attainable vector, costing at most one per row, already paid by $P_0$. This proves the loss bound four with a tie required at four when $h=2v$.

When $h>2v$ the loss is at most two. We show that equality requires a tie. One need consider only $P_0=0$ and cost exactly two, since the displayed constructions already give cost at most two.

* Suppose $y\notin V$. Cost two on its row means it is odd and its free switch is in direction $-y$. Switch, leaving $2y$. If $2y\notin V$, a further single step costs at most two. Even if this uses the same row it gives a different choice from the first construction. If $2y\in V$, switching any odd row outside $y+V$ also leaves a residual outside $V$, giving another choice. The single correction cannot just undo that switch since $y\ne0$. If there is no such odd row, write $y$ as a sum of two directions outside $V\cup(y+V)$. There are $h-2v$ ordered choices, of which at most $v$ are loops. Here $h/v$ is even, since $y+V$ is an involution, so $h\ge4v$. A nonloop gives the desired alternative on even rows.
* Suppose $0\ne y\in V$ and there are at least two odd rows. Each can be switched first. A cost-two correction after a switch uses an odd row and takes the direction away from its other centre. Hence the resulting choices from different first switches are distinct. If only one odd row exists and switching it leaves a correction of cost two, the correction must be on that row. Thus $y=2x$ where $x$ was its switch direction. Two steps of the opposite sign on this row may be unavailable. Instead use a nonloop pair outside $V\cup(x+V)$, possible by $h\ge4v$ as above. These are even rows.
* Suppose $0\ne y\in V$ and every row is even. There are at least four ordered nonloops, since $h-2v\ge4$ except possibly when $v=2$, $h=6$. At order six a nonzero involution cannot be a double, so all four choices are nonloops. Thus there are at least two different unordered choices.

### An improvement in odd order

When $\gcd(h,30)=1$, the loss is at most one. If the loss were two, every possible choice of centres would leave a nonzero residual lying in a signed pair of an odd row. Let $O$ denote the $t$ switch directions from one fixed choice of centres. Then $R=y-S(O)$ is contained in $O\cup(-O)$ and avoids zero.

Let $K$ be the stabilizer of $R$. If $|K|>1$, let $j$ be the number of sign pairs met by $R$ in $Q/K$. They are all nonzero pairs because $R$ avoids $K$. For each such pair, $O$ has at least $|K|$ terms projecting into it, since $R$ fills a coset. In the quotient the subset sumset of the projected sequence is aperiodic. Kneser's theorem applied to the two-point summands gives $2j\ge|R|/|K|\ge1+j|K|$, impossible.

Thus $S(O)$ is aperiodic. Any three distinct terms of $O$ have at least seven subset sums. After canceling common entries, a collision needs all three terms, and two different such relations would imply a zero term or a repeated sign pair by invertibility of two. Among any four terms there is a triple with eight subset sums. Otherwise, up to signs, for fixed $a,b$ the other terms must be $a+b,a-b$. A signed relation among $a,a+b,a-b$ forces $3a=0$ or $a=\pm2b$, both impossible (the latter would repeat a pair). For $t\ge3$, group the terms into triples, with one triple of eight sums if there is a remainder, and the final remainder of one or two terms. Applying Kneser to the blocks gives $|S(O)|\ge2t+1$, a contradiction.

For $t=1$ the two residuals would be $a,-a$ differing by $a$ up to sign, forcing $3a=0$. For $t=2$ the four residuals are exactly $\{\pm a,\pm b\}$. Two pairs differ by $a$ up to sign. The pair $\{a,-a\}$ cannot do so, hence a cross pair must do so and $b=\pm2a$. Likewise $a=\pm2b$, forcing $3a=0$ or $5a=0$. Finally $t=0$ cannot contain the residual. This proves the improvement.


## 7. A numerical test for both targets

Define $D(h,v,\ell)$ by the following rules. They bound $2\sum\delta_i$ **minus one if tied**, with integer values throughout.

* Use zero when $h=v$.
* For $\ell=1,2$ use $h+v-1,4v-1$, respectively.
* Otherwise the bound with no short rows is $D_0=7$ if $h=2v$, $D_0=2$ if $\gcd(h,30)=1$, and $D_0=3$ in all other cases. With short rows and $v\le2$ the bound three from Section 5 suffices. When $\gcd(h,30)=1$, $v=1$, and (8) makes this short-row bound at most zero. Thus for $v\le2$ take $D_0$.
* For $\ell\ge3$ and $v>2$, take the larger of $D_0$ and
\[
 2\ell\big(v-(\ell-2)\max(1,\lceil(h+2-3v)/4\rceil)\big)-1.
\]

If a free $m$-set exists, (4) uses the upper bound $p-2$ at a tie, since some maximizing count vector differs from the marked one. Thus (4), (6) and the loss estimate imply
\[
 2\ell m-h\ell^2-c_q\ell-D(h,v,\ell)\le 2p-2                              \tag{10}
\]
for **every** odd prime $p$ dividing the group order, with $h=n/p$ and $2^q=v=|G[2]|$. Cauchy's theorem supplies an order-$p$ subgroup, and the unique lifts identify $Q[2]$ with $G[2]$.

The inequality gives unconditional upper bounds independent of the large-order argument. For instance when $n=3p$ and $p$ is odd prime, we have $3\mid h=3$ and $v=1$. For any $\ell\ge2$,
\[
 2p-2\ge (2m+1)\ell-3\ell^2-3.
\]
Consequently $m^2<6p$ for $m\ge5$, by using the nearest integer to $(2m+1)/6$ and subtracting at most $3/4$ from the real maximum $(2m+1)^2/12$. For $m\le4$ the claim holds since $3p\ge9$. The only noncyclic type in this family has order nine and is an additive finite field. Both targets therefore hold for this entire family.

The polynomial facts in Sections 1–2 use Alon's Combinatorial Nullstellensatz. Section 3 gives the proofs of the two named prime-field sumset bounds used there. The only further additive results used here are the unique-zero bound proved in [solution.md](solution.md) and Kneser's theorem in the form cited in [effective.md](effective.md).


## 8. A stronger loss bound for a quotient with one involution

We can use the other parity of a row as well. This section improves (10) when $v=2$. It will be useful that the following lemma allows a row of size zero.

### A list indexed by all nonzero elements

Let $P$ be any finite abelian group of order $d$. Use one row of size $n_x\ge0$ at **each** $x\in P\setminus\{0\}$. We can reverse a row, replacing $x$ by $-x$ and its selected count $r_x$ by $n_x-r_x$, translating the target by a constant. Thus in a pair of distinct opposites we have two rows, and at a nonzero involution one row. Write $z$ for the number of empty rows.

At any attainable target maximize $\sum r_x(n_x-r_x)$ as in Section 5. Write $b_x=|n_x-2r_x|$, and put
\[
 w=\sum_{b_x\ge2}(b_x-1).
\]
Then
\[
 w\le z+1,\quad\text{and equality implies a tie}.                          \tag{11}
\]
As in Section 5 each step in the chosen direction $y_x=\pm x$ has gain described by $t(b_x-t)$ for $t$ such steps from this maximizer. In a nonempty balanced row ($b_x=0$) one step of either sign costs one. Denote the number of these rows by $c$. Rows with $b_x=1$ give a sequence $F$ of $s$ free switches of gain zero, one in each such row. For any list of $s$ directions from distinct original rows,
\[
 |S(F)|\ge s+1.                                                           \tag{12}
\]
Indeed if the stabilizer has order $k$, at most $k-1$ terms lie inside it since each original index there is distinct and nonzero. If $t$ lie outside it, Kneser's theorem gives $|S(F)|\ge k(1+t)\ge s+1$.

Group the $r$ rows with $b_x\ge2$ by their chosen direction, obtaining $g$ classes. Two such rows at opposite directions in the same sign pair are impossible, since one step in each would improve the score. A class of total imbalance $B$ permits any $j$ steps for $1\le j<B$ with positive gain. Indeed allocate at least one but fewer than $b_x$ steps to one member and distribute the rest with the others between zero and their imbalances. For a fixed distinguished member this gives every count in the range. The full $B$ steps give zero gain.

Form the sequence $W$ with $B-1$ copies of the direction of each class, of total length $w'=w+r-g$. No nonempty subsequence of $W$ plus any subsequence of $F$ sums to zero, by the positive gain. In any ordering of $W$ write $p_j$ for the sum of its first $j$ entries. For any consecutive list of $a$ positive indices the union of $p_j+S(F)$ has size at least $a+s$. Indeed the final translate contributes at least $s+1$ positions. Each earlier $p_j$ is outside every later translate by the same positive-gain observation on the intervening segment. This union avoids zero.

Set aside $g+c$ distinct additional nonzero residues. For each class use the negative of its direction. For each balanced nonempty row use one of its two signs, avoiding all previous choices. This is possible since a noninvolutory pair contains two rows, while an involution has just one. If there is no tie, none of these residues is in the union using all $w'$ positive indices. Hitting a balanced residue would allow correction at cost one. Hitting a negative class direction permits one more step in that class, with gain still nonnegative overall, since even its full imbalance is allowed. Either correction gives a different count vector. When $r>0$ this yields
\[
 d\ge1+w'+s+g+c=1+w+r+s+c,
\]
so $w\le z$ by $d=1+z+r+s+c$. The case $r=0$ is immediate.

Allow ties. When $g\ge2$ start $W$ with two different directions and use positive indices $2,\ldots,w'$. Every prefix used has positive gain from at least two classes. The same exclusions now hold since either correction leaves a strictly positive gain. The count loses just one position, giving $w\le z+1$.

For a single class with a member of imbalance at least three, use that member as distinguished in the allocation above. Every prefix has gain at least two. All balanced residues are excluded, and omitting the one class residue gives $w\le z+1$. A single row of imbalance two gives $w=1$. The only remaining possibility has two rows of imbalance two in a single class and $z=0$, with $w=2$.

To exclude it, start instead at nearest centres for every row. Odd rows have two centres and give free switches. With no empty rows, the attainable target can be reached from centres at cost at most one. In fact if there are $s'$ odd rows, their switches have at least $s'+1$ subset sums by (12). For the other $d-1-s'$ rows either sign of a single step is possible at cost one. Together with zero these directions occupy at least $d-s'$ points. The sizes sum to more than $d$, so the two sets can attain any required correction. The putative maximizing vector in this remaining possibility has cost two from the centres, a contradiction. This proves (11).

As a consequence for every $\ell\ge1$ the loss $\sum\delta_x$ is at most one, with equality requiring a tie. An empty row contributes $-\ell^2$. For $b_x\le1$ the loss is nonpositive. For $b_x\ge2$ we have $\delta_x=t(b_x-t)\le 1+\ell(b_x-2)$ for $t=\ell-\min(r_x,n_x-r_x)$, by subtracting $(t-1)^2$ from $1+t(b_x-2)$. If $r\ge1$ the total is at most
\[
 \ell w-(\ell-1)r-\ell^2z\le1,
\]
as asserted. With $r=0$ the loss is nonpositive.

### The opposite parity in a signed row

Let the $b\ge1$ weights in the even row of Section 3 be distinct up to sign and nonzero. Suppose $L=T_{b-1}\le p-1$. Odd selections have at least $L+1$ distinct sums in $\mathbb F_p$.

Otherwise take the signed grid from Section 2, the collision polynomial, and the parity factor $\prod X_i-\prod w_i$ which vanishes for even selections. Multiply by $L$ linear cuts as in (1), containing all odd sums, repeating values or adding arbitrary cuts as necessary. The resulting polynomial vanishes on the grid and has degree equal to the grid bound.

Construct a model with the same highest-degree part. On the shorter grid for the model weights $1,\ldots,b-1,0$, in that order, allow all negatives and all positives at the current or later positions. Zero occurs once per side, so each side is shorter by exactly one. These model labels have distinct squares since $b\le(p-1)/2$ for the original nonzero weights. Take the collision polynomial and the $L$ cuts for the nonzero integers $1,\ldots,L$, now with the model total. Wherever the collision polynomial survives, the coordinates are a signed permutation. The integer sum of the negatively chosen weights lies in $[0,L]$. Thus the model polynomial so far is nonzero just at the model point. Indeed all positive nonzero weights must occupy their own positions by triangularity, with zero forced last. Enlarge each side by an arbitrary new field element $u_i$, possible since the original side length was at most $2b\le p-1$. Multiply by $\prod_i(X_i-u_i)$ to kill those additions. The model is still nonzero just once, and now has the required top degree part. This contradicts the shift principle of Section 1.

### Application when $v=2$

Assume $h>2$ and $Q[2]=\{0,y\}$. Write $b$ for the number of terms above $y$. When $b>0$ we can repair either parity using at least $1+T_{b-1}$ different field sums each. If $e_y$ is present this follows from the unrestricted signed row of size $b-1$, with $e_y$ used to correct parity as needed. If absent, the even selection bound gives $T_{b-1}\le p-1$, so the odd selection argument applies. Adding the zero row by Cauchy–Davenport suffices.

Thus in (4) it is enough to require the count condition **modulo $V$**. A vector different from the marked one still cannot give the marked sum, and for the marked vector the original bound still holds. The ordinary rows project to exactly the indexing of (11) on $P=Q/V$. In fact each pair of distinct opposites in $P$ has two rows above it, and each nonzero involution in $P$ has two mutually opposite lifts giving a single row. Equation (10) now holds with $D=1$ at every slope. When $b=0$ the even row's lower estimate in (6) has slack $\ell(\ell-1)$ in twice the bound. Hence we can use
\[
 D_{\rm new}=\max(1,D(h,2,\ell)-\ell(\ell-1)).
\]
In particular $D_{\rm new}=1$ for $\ell\ge3$.

For order $4p$ with $p$ odd prime and a cyclic group, take the nearest $\ell$ to $m/4$ for $m\ge10$, rounding a half upwards. Then $\ell\ge3$, and $2\ell m-4\ell^2$ is the largest even integer at most $m^2/4$ (in the case $m\equiv2\bmod4$ the value $m^2/4$ is odd). If $m^2\ge8p$ this contradicts (10) with $D_{\rm new}=1$. For $m<10$ a violation would have $4p\le40$, already included in the small search. The noncyclic type was covered in Section 4. Thus both targets hold for all groups of order $4p$.
