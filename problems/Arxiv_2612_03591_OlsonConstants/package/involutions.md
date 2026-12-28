# A bound in the presence of an involution

Here we prove both assertions for zero-sum-free sets **containing at
least one involution** in \(V\times(K,+)\), where
\(V=\mathbb F_2^q\) and \(K\) is a finite field of odd order \(P\).
This result is a paper proof. It has no lower bound on the field size,
the rank or the size of the set. At even order the cyclic lower
construction converts the strict square inequality into the comparison
with the cyclic group.

Write \(v=2^q\). Suppose \(A\) is zero-sum-free of size \(m\).
Let \(r_x\) count its terms above \(x\in V\).
Let \(D=\{x:(x,0)\in A\}\), \(d=|D|\), \(W=\langle D\rangle\),
\(s=|W|=2^d\), \(w=v/s\). Indeed \(D\) is independent. Delete the
\(d\) terms and set \(n_x=r_x-1_{x\in D}\). For the remaining terms the
only subset whose field sum is zero and whose first component is in
\(W\) is empty. Otherwise appending the unique subset of the deleted
terms giving that first component makes a nonempty zero sum.

## A choice of signs for the rows

For any choice of signs \(e_x=\pm 1\) we have
\[
 2P-2\ \ge\ \sum_x n_x^2
      +\min_{\chi\in\widehat{V/W}}\sum_x e_x n_x\chi(x).
 \tag{1}
\]
Here \(\chi(x)=\pm1\), viewed as a field element when used in a
polynomial. To prove (1), at a row with \(n=n_x>0\) list its nonzero
field entries as \(a_1,\dots,a_n\). Their squares are distinct, since
opposite entries in the same row give a zero pair. Use \(n\) variables
with the \(i\)th grid set \(\{-a_1,\dots,-a_n,a_1,\dots,a_i\}\).
Include a squared-coordinate Vandermonde
\(\prod_{i<j}(X_j^2-X_i^2)\). At a surviving point the signed entries
use each square once, and a negative sign marks an entry included
in the subset. When all signs are positive the point is forced to be
\((a_1,\dots,a_n)\), by induction on the slots.

Write \(L\) for half the sum of all original field entries minus half
the sum of all variables. The polynomial \(1-L^{P-1}\) tests the
field sum. Multiply by all the Vandermondes and by
\[
 \frac1w\sum_{\chi\in\widehat{V/W}}
       \prod_{x:e_x\chi(x)=-1}\frac{\prod_i X_{x,i}}{\prod_i a_{x,i}} .
\]
At a surviving point the last factor equals the product of the
\(e_x\) over the chosen entries times the indicator that the sum of
their first components belongs to \(W\). Thus there is exactly one
nonzero evaluation. Tensor product Lagrange interpolation gives total
degree at least the sum of all the grid sizes diminished by one per
slot. Subtracting the Vandermonde degrees leaves
\(\sum_x n_x(n_x+1)/2\). Bounding the remaining degree above by
\(P-1+\max_\chi\sum_{e_x\chi(x)=-1} n_x\) proves (1).
This part allows \(d=0\). It uses one sign per **whole row**.

## Reducing to unweighted signs

Suppose now that \(d\ge1\). For \(k<w\) let \(D_w(k)\) be the least
integer such that any \(k\) distinct nonzero elements of \(V/W\)
admit signs for which the signed sum of their character values is
at least \(-D_w(k)\) simultaneously for every character.

Put \(\mu=m/v\), write \(\mu=t+\delta\) for an integer \(t\) nearest
to it and set \(a=|\delta|\le 1/2\). Take \(e_x=1\) for \(x\in W\).
The contribution on \(W\) after replacing \(\sum r_x^2\) by
\(m^2/v+\sum (r_x-\mu)^2\) is
\[
 \sum_{x\in W}\big((r_x-\mu)^2 + (1-2\,1_{x\in D})r_x\big)
 \ \ge\ s a^2-2da.
\]
Indeed when \(\delta\ge0\) the integer minima in the plus and minus
cases occur at \(t\) and \(t+1\), giving the displayed lower bound
plus \((s-2d)t\). When \(\delta<0\) the minima occur at \(t-1\)
and \(t\), giving the bound plus \((s-2d)(t-2a)\). Both extras
are nonnegative.

For each nonzero coset of \(W\) arbitrarily pair its \(s\) entries
and give the two members of a pair opposite signs. For a pair of
sizes \(u,u'\), put \(j=|u-u'|\), \(b=j\bmod 2\). We have
\[
 (u-\mu)^2+(u'-\mu)^2
 \ \ge\ 2a^2+b(1-2a)+(j-b).
\]
For even \(j\), use the integral midpoint and \(j^2/2\ge j\).
For odd \(j\), use the half-integral midpoint and
\((j^2-1)/2\ge j-1\). The choice of signs makes the contribution
to the signed sum any of \(\pm j\). First use only the part \(\pm b\).
Cancel these in pairs within each coset, leaving one unit precisely
on each coset with odd total size. If there are \(k\) such cosets,
choose signs on those units to give the bound \(-D_w(k)\).
The discarded parts have absolute sum at most \(\sum(j-b)\),
which the displayed inequality pays for. Equations above give
\[
  2P-2\ge m^2/v+v a^2-2da+k(1-2a)-D_w(k)
  \ge m^2/v+k-(k+d)^2/v-D_w(k).                           \tag{2}
\]

## Bounding the discrepancy

We show \(D_w(k)< k+2-(k+d)^2/(w2^d)\). This gives \(m^2<2vP\)
by (2). All plus signs give \(D_w(k)\le\min(k,w-k)\), by summing
over the entire group for nonprincipal characters. Also
\[
 w\sum_{i=0}^j\binom{k}{i}<2^k
 \quad\Longrightarrow\quad D_w(k)\le k-2(j+1)
\]
by avoiding all Hamming balls of radius \(j\) about the negatives
of the \(w\) character restrictions.

For \(k=0\), \(d^2/2^d\le9/8\) suffices. For \(k=1\),
\((1+d)^2/2^d\le9/4\) and \(w\ge2\). For \(k\ge2\),
\((k+d)^2/2^d\) is largest at \(d=1\) by consecutive ratios.
The following complete integer check covers powers \(w\le128\).

```python
from math import comb

if not __debug__:
    raise RuntimeError("assertions required")
for i in range(8):
    w = 2**i
    for k in range(2,w):
        b = min(k,w-k)
        size = 0
        for j in range(k+1):
            size += comb(k,j)
            if w*size < 2**k:
                b = min(b,k-2*(j+1))
        assert 2*w*(k+2-b) > (k+1)**2
```

For \(w\ge256\) and \(k\ge 2w/3\), the bound \(w-k\) suffices.
Indeed \(2k+2-w-(k+1)^2/(2w)\) is increasing up to \(w-1\)
and positive at \(2w/3\). For \(k<2w/3\) let
\(j=\lfloor (k+1)^2/(4w)\rfloor-1\). If \(j<0\) use \(D_w(k)\le k\).
Otherwise \(j\le k/6\) and \(k\ge2\sqrt w-1>3\log_2 w\), the last
inequality following at 256 and then by differentiation. The generating
function gives
\[
 \sum_{i=0}^j\binom{k}{i}\le5^{k/6}(6/5)^k<2^{2k/3},
\]
where \(5(6/5)^6<16\). The Hamming bound now gives the required
strict inequality, since \(j+1>(k+1)^2/(4w)-1\).

The assumption \(d\ge1\) matters in this proof. A nonzero coset is
partitioned into pairs. There is no such pairing step for singleton
cosets.


## Using two characters when there is no involution

Suppose \(d=0\) and \(v\ge4\). Fix a positive integer \(t\), and put
\[
 C=tm-vt^2/2,\quad B=P-1-C,\quad b=|m-vt|.
\]
When \(B<0\), (1) already excludes the size by the argument for
(6) of [projection.md](projection.md). For \(B\ge0\) define
\[
 (R,J)=
 \begin{cases}
 (t,b-3B)&m<vt,\\
 (t+1,v/2-B)&m\ge vt .
 \end{cases}
\]
Here is a sufficient condition for the size to be impossible.
\[
 tJ>B,\qquad \min(b-v/4,vt/2)>2B+R.                     \tag{3}
\]
For each character write \(C+c_\chi=\sum_x(r_x^2+\chi(x)r_x)/2\)
and \(u_x=r_x-t\). For the principal character \(c_1\ge vt/2\).
For any nonprincipal character
\[
 c_\chi=\sum_x u_x(u_x+\chi(x))/2\ge0.
\]
Two distinct nonprincipal characters satisfy
\(c_\chi+c_\psi\ge b-v/4\). Indeed take \(\epsilon=\pm1\) with
\(\epsilon\sum u_x=b\). The integer
\(u_x^2+((\chi(x)+\psi(x))/2-\epsilon)u_x\) is nonnegative except
possibly when both characters take value \(-\epsilon\), and even
then it is at least \(-1\). There are exactly \(v/4\) such rows.

Apply (1) first with all signs plus. Some nonprincipal \(\chi\)
has \(c=c_\chi\le B\). On its negative half there are at least \(J\)
rows with \(t\le r_x\le R\). For \(m\ge vt\), each exception costs at
least one in \(c\). For \(m<vt\), put \(z_x=-\chi(x)u_x\), so
\(\sum_{\chi=1}z_x-\sum_{\chi=-1}z_x=b\) and
\(\sum z_x(z_x-1)/2=c\). On the positive half the sum of the \(z_x\)
is at most \(v/2+c\), since \(z\le1+z(z-1)/2\) for integral \(z\).
On the negative half the sum of the absolute values of negative
\(z_x\) is at most \(c\), and there are at most \(c\) negative entries.
Thus at most \(v/2+3c-b\) entries on that half are nonzero.

Take such rows on the negative half until their total size \(L\)
first exceeds \(B-c\). This is possible by (3), and \(L\le B-c+R\).
Reverse their signs in (1). The new value for \(\chi\), after division
by two, is \(C+c+L>P-1\). All other values after division by two are
at least \(C+\min(b-v/4,vt/2)-c-L>P-1\), a contradiction.
In the table this test is used only at \(m^2\ge2vP\), so the case of
an involution has already been dealt with by (2).

## A separate bound from cancelling equal binary coordinates

This last part also applies to \(V\times H\) for an odd abelian
\(p\)-group \(H=\prod_i C_{p^{a_i}}\). Set
\(R_0=\sum_i (p^{a_i}-1)\). For every assignment of signs to the
\(m\) elements there is a character of \(V\) such that at most
\(R_0\) products of the sign with the character are negative.
Indeed use the product in the group algebra over \(\mathbb F_p\)
of factors \(1+e_j\chi(x_j)[h_j]\), for terms \((x_j,h_j)\).
The average over characters of the coefficient at zero equals one
by freeness. With more than \(R_0\) negative products the whole
product is zero by the coordinate generator bound. See
`Cover.distance_bound` in [Cover.lean](Cover.lean).

Pair off repeated binary coordinates and assign opposite signs to
each pair. The unpaired coordinates are distinct, possibly including
zero. For \(k\) unpaired entries, the same two estimates for
\(D_v(k)\) above still apply, now allowing \(k=v\). Choose signs
from these estimates and then negate **all** signs. The number of
negative products for each character is at least
\((m-D_v(k))/2\). Consequently
\[
  m\le2R_0+\max_{\substack{0\le k\le\min(v,m)\\k\equiv m\bmod2}}D_v(k).
\]
For rank three and even \(m\), the maximum is at most two. The only
case needing the Hamming estimate is \(k=4\), where eight character
restrictions cannot exhaust the sixteen sign choices. For a field
of square odd order \(P=p^{2a}\), at \(m=4p^a\) we have
\(m-2R_0=4p^a-4a(p-1)\ge4\) by the binomial theorem.
This settles the equality case left by rounding in Section 4 of
[projection.md](projection.md). Thus **both questions hold at
every rank-three binary group times an odd finite field**.
