# Unipotent multipliers in growing dimension and growing rank

**Round 3 theorem (paper proof).** Let \(D\in\mathrm{SL}_n(q)\) be unipotent with \(r=\operatorname{rank}(D-I)\ge2\). Let \(h\) be the sum of the sizes of its nontrivial Jordan blocks. The class of its image in \(\mathrm{PSL}_n(q)\) satisfies the original inequality for all normal subsets if
\[
 n>
 \begin{cases}
   7r+2h-6 & (r\text{ even}),\\
   12r+2h-8 & (r\text{ odd}).
 \end{cases}
\]
In particular **\(n\ge16r-7\) suffices in all cases**, and \(n\ge11r-5\) suffices in even rank, since \(h\le2r\). There is no restriction on \(q\). [Rank one](linear_transvection.md) and [rank two](linear_rank_two.md) have separate results without these dimension bounds.

Sections 1–5 first give the independent sufficient condition
\[
                  n>6r^2+2r(h-1).                       \tag{1}
\]
Sections 6–7 improve this to the linear bounds above. They use the single-window lemma of §2, the merging and recovery proof of §3, and the singleton assignment at the end of §5. They do not need the Sylvester argument of §4. For either bound \(n>h\), so there is a singleton in the target.

An intermediate result without the quadratic bound is that any invertible \(x\) of minimal polynomial degree at least \(2r+1\) admits \(y\) **special linearly conjugate to \(x\)** with \(x^{-1}y\) of the prescribed unipotent type. For small minimal degree we use repeated elementary divisors. [RankTwo.lean](RankTwo.lean) checks the positive-image, layer and greedy-selection lemmas used below. It is important here to merge only one primary type at a time, so that one large elementary divisor recovers all the deleted data.

## 1. The graph and the orbit sizes

For this proof use the ordinary relation \(Y\subseteq XC\) on projective classes. The target has a singleton block by the dimension hypothesis, so the full linear centralizer has arbitrary determinant. The target is unchanged by full linear conjugation and by inversion, the latter because inverse unipotents have the same block sizes. Hence the relation is symmetric.

Group the actual vertices in orbits under full linear conjugation. These correspond to full linear labels of determinant one modulo central scaling. Give each orbit its number of actual vertices as weight. As in [linear_homology.md, §1](linear_homology.md), this number is \(e/v\), where \(e\) is the gcd of \(q-1\) and all elementary-divisor exponents, and \(v\) is the size of the image of the scalar stabilizer acting by translations on the determinant quotient of order \(e\).

It suffices to assign each orbit without an orbit self-edge a distinct neighboring orbit of at least its weight. In fact, replace every orbit by as many formal copies as its weight, allowing all edges between copies of joined orbits. Every copy of a loopless orbit can then be assigned a distinct neighbor, which proves the independent-set criterion on this symmetric graph. A matching there gives a transport on orbits. For each positive entry average one actual edge over full linear conjugation to make its margins uniform in the two orbits. This yields unit margins and the original inequality by summation over any normal subset. This reasoning allows the assigned neighbors themselves to be loopless.

## 2. A commutator with prescribed Jordan sizes

Write the desired nontrivial block sizes as \(k_i+1\), where \(k_i\ge1\) and \(\sum k_i=r\). We describe short lists of positions, each with local indices starting at 0. In a list of length \(m\), specify a strictly upper triangular matrix \(H\) by its nonzero positions, all with value 1. No row 0 is used. Let \(B\) be obtained by shifting both indices of each position down by one, and put
\[
                    N=(I+B)^{-1}(H-B).                       \tag{2}
\]
We require the nontrivial Jordan sizes of \(I+N\) to be exactly the indicated sizes and the union of the row indices used in \(H,B\) to have cardinality exactly the rank cost \(\sum k_i\) for that list.

Here are all the initial lists. In the table \(k\) means the desired block size **minus one**, and the last column gives the positive ranks of \(N,N^2,\ldots\), followed by zero.

| Values of \(k_i\) | \(m\) | Positions of \(H\) | Ranks |
|---|---:|---|---|
| 2 | 3 | \((1,2)\) | \(2,1,0\) |
| 3 | 5 | \((1,2),(2,4)\) | \(3,2,1,0\) |
| 1, 1 | 4 | \((1,3)\) | \(2,0\) |
| 1, 1, 1 | 6 | \((1,5),(2,4),(2,5)\) | \(3,0\) |
| 2, 1 | 5 | \((1,2),(2,3),(1,4)\) | \(3,1,0\) |
| 3, 1 | 6 | \((1,3),(4,5)\) | \(4,2,1,0\) |

These computations hold in every characteristic. [The integer checker](check_unipotent.py) computes (2) over \(\mathbb Z\) and verifies the ranks by vanishing of all larger minors and existence of a unit minor. In each row with a largest \(k\ge2\), \(N^k e_{m-1}\) also has a coordinate \(1\) or \(-1\).

To increase that largest \(k\) by two, append two positions and add \((m,m+1)\) to \(H\). In (2) the old list is unchanged, and
\[
                 Ne_m=-e_{m-1},\qquad
                 Ne_{m+1}=e_m-e_{m-1}.
\]
Indeed the previous \(B\) had zero last column. The two new images add two to the rank since the previous image had zero last coordinate. The nilpotency index increases by two and the new final basis vector again witnesses it, with a unit coordinate at the last nonzero power. The total number of blocks is unchanged. Every list being extended has at most two blocks, so the dimension and the new largest size force exactly the claimed sizes. The new row indices \(m-1,m\) are fresh.

Any number of ones except one is a sum of twos and threes, so group those ones by the third and fourth rows. A lone one can be grouped with any \(k\ge2\), which exists by \(r\ge2\), using one of the last two rows and extensions. All other \(k\)'s use the first two rows and extensions. Every list has length at most twice its rank cost, so the concatenated length \(M\) is at most \(2r\).

Suppose the minimal degree of \(x\) is at least \(2r+1\). Choose independent \(e_i=x^i e_0\), \(0\le i\le M\), and put the above \(H\)'s on positions \(0,\ldots,M-1\), vanishing on \(e_M\) and a complementary basis. Set \(A=I+H\) and \(y=A^{-1}xA\). On the first \(M\) positions \(x^{-1}Hx\) is exactly the concatenation of the shifted \(B\)'s. No first row of a list was used, and the extra vector \(e_M\) prevents any end effect in the last column. Thus \(x^{-1}y-I\) restricts to the direct sum of (2) there.

One more check is necessary for the action on the other vectors. On the **whole space**, the images of \(H\) and \(x^{-1}Hx\) lie in the span of the \(r\) indicated rows, because \(x^{-1}e_i=e_{i-1}\) at every used row. This span is preserved by \(I+x^{-1}Hx\) and its inverse. Hence \(x^{-1}y-I\) has rank at most \(r\) globally and already attains that rank in the first \(M\) positions. The images therefore agree, as do the images of every positive power. The extra dimensions contribute only singleton blocks. This proves the intermediate result, with \(\det A=1\).

## 3. Repeated elementary divisors of degree at least two

All remaining loopless orbits have minimal polynomial degree at most \(2r\). In particular each elementary divisor has degree at most \(2r\). Suppose there are at least \(r+1\) copies of a single elementary divisor \(P=p^j\) with \(p\) monic irreducible and \(d=\deg P\ge2\). Replace \(r+1\) copies by **one** elementary divisor \(P^{r+1}\). We show that this is an edge even when the prescribed multiplier has many different block lengths.

On those \(r+1\) summands take identical companions \(T\) of \(P\), with \(Te_i=e_{i+1}\) for \(1\le i<d\) in each summand (now using indices starting at 1). Write \(f=e_d^t\). Take the multiplier \(I+U\) with only the following immediately upper off-diagonal blocks:
\[
                         U_{i,i+1}=u_i f,\qquad 1\le i\le r.
\]
Split the string of \(r\) block arrows into runs of lengths \(k_1,k_2,\ldots\). Put \(u_i=e_d\) except at an index \(i>1\) starting a new run, where \(u_i=e_{d-1}\). A product of consecutive arrows is nonzero exactly when it stays within one run, since the intervening scalars are \(f(u_i)\). Consequently
\[
             \operatorname{rank} U^t=\sum_i\max(0,k_i-t+1)
                  \qquad(t\ge1).
\]
Indeed the different nonzero products for a fixed power occupy disjoint block rows and columns and have rank one each. This is exactly the required Jordan type.

The product with the old matrix has diagonal blocks \(T\) and immediately upper blocks \(Tu_i f\). It is cyclic. Over the algebraic closure each eigenvalue of \(T\) has one-dimensional right and left eigenspaces. For a nonzero left eigenvector \(v\) and right eigenvector \(w\), \(vTu_i\ne0\) and \(fw\ne0\). This follows since \(u_i\) is cyclic (every basis vector is a power of the invertible \(T\) on \(e_1\)) and \(f\) is cyclic for the dual. In the eigenvector equations any last nonzero component below the first block would be a multiple of \(w\), and the preceding equation multiplied by \(v\) would force this multiple to vanish. This leaves just one eigenvector dimension for each eigenvalue. The characteristic polynomial is \(P^{r+1}\), proving the replacement.

The output has a unique elementary divisor of degree greater than \(2r\) because \((r+1)d\ge2r+2\). This recovers \(P\) by taking the monic \((r+1)\)-st root, and then the entire input. Recovery commutes with scalar scaling, so choices of a repeated divisor need not be made equivariantly for an injection on orbits.

**Weight check.** Write \(e_x,e_y\) for the two splitting numbers. Clearly \(e_x\mid e_y\). Each scalar stabilizing the output stabilizes \(P\) by uniqueness of the large elementary divisor and hence stabilizes the input. Its action on the new determinant quotient, reduced modulo \(e_x\)-th powers, is the old action. To see this, use the same conjugator on all unchanged summands, which form a stable multiset. On the changed summands the old and new power-basis conjugator determinants differ by a scalar power with exponent, up to sign,
\[
           \binom{(r+1)d}{2}-(r+1)\binom d2
                    =\binom{r+1}{2}d^2 .
\]
The stabilizing scalar has order dividing \(d\) by the nonzero constant term of \(P\), so this factor is 1. Therefore the map from new determinant labels onto old labels descends to a surjection after taking their respective scalar orbits. The new projective orbit weight is at least the old one.

## 4. A second way to produce a self-edge

Here is a quadratic bound on the total dimension needed in place of a direct count of all primary exponents. Call two elementary divisors \(p_i^{j_i},p_l^{j_l}\) compatible if either \(p_i\ne p_l\), or \(p_i=p_l\) and \(|j_i-j_l|\ge2\).

Suppose we can choose disjoint lists of elementary summands, one list of length \(k_i+1\) for each required block, with successive summands compatible. Then there is a self-edge. To prove this, write \(X_i\) for the action on a chosen summand \(V_i=\mathbb F_q[t]/(p_i^{j_i})\), and \(a_i=\lceil j_i/2\rceil\). Choose \(u_i\) in \(p_i^{j_i-a_i}V_i\) outside \(p_i^{j_i-a_i+1}V_i\), and a functional \(f_i\) killing the latter subspace with \(f_i(X_i^{-1}u_i)=1\). Invertibility of \(X_i\) preserves both layers.

For successive \(i,l\) every intertwiner \(T:V_i\to V_l\) satisfies \(f_l T u_i=0\). For different primes the intertwiner vanishes. For the same prime, \(T u_i\) is killed by \(p^{a_i}\) and belongs to \(p^{j_i-a_i}V_l\). If \(j_l\ge j_i+2\), then \(a_i<a_l\). If \(j_i\ge j_l+2\), then \(j_i-a_i>j_l-a_l\). Either gives membership in the required vanishing layer. The trace pairing on opposite rectangular matrix spaces now gives a solution \(H_{il}\) of
\[
              X_i H_{il}-H_{il}X_l=u_i f_l .
\]
Indeed the annihilator of the image of the left-hand operator consists exactly of the intertwiners \(T X_i=X_l T\), and the right-hand side pairs with them by \(f_l T u_i\).

On each list put \(A=I+H\) with just these blocks on the first upper block diagonal. For \(y=A^{-1}xA\),
\[
              x^{-1}y-I=x^{-1} A^{-1}(xA-Ax).
\]
On a list of length \(k+1\) this has rank \(k\), the rank of the separate \(u_i f_l\) blocks before the invertible left multiplication. It is strictly upper block triangular, with first upper blocks \(X_i^{-1}u_i f_l\). The product of all \(k\) of these is nonzero by the functional normalizations. Thus its \(k\)-th power is nonzero, so its rank \(k\) is exhausted by a single block of size \(k+1\). Taking the disjoint lists together proves the self-edge assertion.

## 5. The quadratic bound and the singleton assignment

Suppose §3 does not apply, so every elementary divisor of degree at least two occurs at most \(r\) times. Suppose also that no rational singleton occurs \(2h\) times. Then for any particular summand at most \(6r^2\) dimensions are incompatible with it, counting its own type. Indeed only the same irreducible with at most three exponents can be incompatible. Each such type of degree at least two occupies at most \(r\cdot2r\) dimensions. If the list includes a rational singleton, the only possible types are powers 1, 2, 3 of a linear polynomial, of total mass at most \(2h-1+5r\le6r^2\) for \(r\ge2\).

Select the lists of §4 greedily. Before any choice at most \(h-1\) summands have been used, of total dimension at most \(2r(h-1)\). Even excluding the incompatible choices for the preceding summand, (1) allows another choice. Section 4 gives a self-edge.

Thus every remaining loopless input has some \(a\) with at least \(2h\) singleton blocks \([a]\). On \(h\) of them use exactly the nontrivial blocks of \(D\); this replaces \(h\) singletons by the prescribed Jordan lengths at \(a\). The source has orbit weight one, and all output elementary divisors have degree at most \(2r\). These outputs cannot meet those of §3.

For a collision between two orbits align the output labels by a central scalar. If the chosen eigenvalue agrees, remove the prescribed multiset and restore the singletons to recover the input. If the choices are \(a\ne b\), then the first input has at least \(h\) singletons at **each** of \(a,b\). This gives a self-edge. Indeed for each prescribed nontrivial Jordan length put alternating diagonal entries \(a,b,a,b,\ldots\) in a separate block of that length. Conjugate this diagonal matrix by a unit upper triangular matrix with ones immediately above the diagonal. In the ratio of the old and conjugate matrices the diagonal is one and every immediately upper entry is nonzero, since successive eigenvalues differ. The ratio is regular unipotent on each chosen block. Take the identity ratio elsewhere. Thus such a collision is impossible on the chosen loopless inputs.

The two assignments give the required injection with sufficient orbit weights under (1). The next argument weakens the dimension requirement to a linear one.

## 6. A linear bound using disjoint windows

There is a more efficient self-edge construction when many cyclic summands are available. It works even when they are all identical, including the case of a repeated irreducible polynomial. This avoids the compatibility restriction of §4 on those summands.

**Window lemma.** Let \(r\ge2\). Put \(b=3\) for even \(r\) and \(b=4\) for odd \(r\). Suppose \(x\) admits \(r\) vectors, each with its first \(b\) successive powers under \(x\) starting at power 0, such that all \(br\) vectors together are independent. Then for every unipotent type of deviation rank \(r\), there exists \(H\) of determinant one such that \(x^{-1}H^{-1}xH\) has this type.

Write \(d=\lceil r/2\rceil\). Name the starting vectors of the first \(d\) windows \(w_j\), let \(u_j=xw_j\), and use \(W,U\) for the maps from \(\mathbb F_q^d\) with these respective columns. The other \(r-d\) windows, starting at \(z_i\), will ensure independence of certain rows. Let \(F\) be a matrix with rows \(f_1,\ldots,f_d\) satisfying \(FU=0\). Write \(A=FW,\ B=FxU\), and set
\[
 H=I+UF,\qquad K=x^{-1}H^{-1}x=I-WFx,\qquad
 N=KH-I=UF-W(Fx+BF).
\]
Since \((UF)^2=0\), \(H\) is invertible of determinant one and the formulas follow by multiplication. Because \([U\ W]\) is injective and \(BF\) is a combination of rows of \(F\), the rank of \(N\) equals the row rank of the stack of \(F,Fx\).

**Even \(r=2d\).** We can choose \(A,B\) arbitrarily. Prescribe the values of \(F\) on the columns of \(W,U,xU\) as \(A,0,B\). Also prescribe \(Fz_i=0,\ Fxz_i=e_i\), using the \(d\) remaining windows. A row dependence on \(F,Fx\) vanishes first on the \(Fx\) coefficients by evaluating at the \(z_i\), then on the \(F\) coefficients by evaluating at \(xz_i\). Thus the rank is \(2d\) and \(\operatorname{im}N\) is the entire span of the \(w_j,u_j\).

**Odd \(r=2d-1\).** Here \(d\ge2\). Impose
\[
       f_d=f_1 x,\qquad A_{d,*}=0,\qquad B_{1,*}=0.
\]
All other entries of \(A,B\) are free. Indeed prescribe the first \(d-1\) rows on \(W,U,xU\) as above, and put \(f_1(x^3w_j)=B_{dj}\). This gives exactly the required last row on \(W,U,xU\) and retains \(FU=0\). On the first auxiliary triple \(z_1,xz_1,x^2z_1\), give \(f_1\) values \(0,0,1\), with the other rows among the first \(d-1\) vanishing. For each \(2\le i\le d-1\) use the triple from \(z_i\) to give \(f_i\) values \(0,1,0\), with the other first \(d-1\) rows vanishing. Extend the first \(d-1\) rows to the whole space and then define \(f_d=f_1x\).

The rows \(f_1,f_1x,f_1x^2\) and \(f_i,f_ix\) for \(2\le i<d\) are independent. In a dependence, evaluations at \(z_1,xz_1\) kill the coefficients of \(f_1x^2,f_1x\) in that order. Evaluations at \(z_i,xz_i\) for \(i\ge2\) kill the corresponding \(f_ix,f_i\) coefficients. Finally evaluate at \(x^2z_1\). Hence the stack has rank \(2d-1\). The coefficient of \(w_1\) in \(N\) is the negative of that of \(u_d\), by \(B_{1,*}=0,\ f_d=f_1x\). Therefore a basis of the image is
\[
       w_2,\ldots,w_d,\quad u_1,\ldots,u_{d-1},\quad v=u_d-w_1 .
\]

**Prescribing the chains.** The nontrivial blocks of the target have lengths \(k_i+1\), where \(\sum k_i=r\). We want lengths \(k_i\) on the image. In even rank use the \(d\) basis vectors of each kind, \(w,u\). In odd rank choose an odd \(k_i\) and remove its last position for now, leaving \(d-1\) vectors of each kind. Fill the positions consecutively, alternating the kinds throughout the concatenation of the lists, so the counts agree. In odd rank put \(v\) at the removed position. It may form a list by itself.

On the image, \(H-I\) sends \(w_j\) to \(\sum_i u_i A_{ij}\) and kills the \(u\)'s. Likewise \(K-I\) sends \(u_j\) to \(-\sum_i w_i B_{ij}\) and kills the \(w\)'s. In odd rank the extra vector \(v\) maps under these two deviations to \(-\sum_i u_i A_{i1}\) and \(-\sum_i w_i B_{id}\), respectively. These are free columns with the indicated missing row in each. We can therefore give each noninitial vector precisely one arrow to its predecessor in its own list, choosing \(H-I\) when that predecessor is a \(u\) and \(K-I\) when it is a \(w\). Set unused entries to zero. On each list the product deviation
\[
                  N=(H-I)+(K-I)+(K-I)(H-I)
\]
is strictly upper triangular with the whole first superdiagonal equal to one, since the last term moves two steps. Its Jordan type there is a single block. The lists are separate. Thus \(N\) acts nilpotently on its own image with the requested sizes \(k_i\). It is nilpotent on the whole space, and passing from a nilpotent map to its image shortens each block by one. This proves the window lemma, including all singleton blocks by dimension.

## 7. Counting what can remain

Let the invariant factors of a loopless input have degrees \(d_i\). Separate their cyclic power bases into disjoint windows of length \(b\) as in §6. We must have \(\sum_i\lfloor d_i/b\rfloor\le r-1\). For \(d_i\ge b\),
\[
               d_i\le (2b-1)\lfloor d_i/b\rfloor .
\]
Thus these large summands use at most \((2b-1)(r-1)\) dimensions. We still have the single-window result of §2, so the minimal polynomial degree is at most \(2r\) and the assignments in §§3 and 5 remain valid with exactly the same recovery and weight checks. Suppose neither assignment applies.

All smaller invariant factors divide the largest among them, say \(P\), of degree at most \(b-1\). If there are none, the large-summand bound already suffices. The number of possible elementary types \(p^j\) dividing \(P\) is at most \(\deg P\), since it is the sum of the exponents in \(P\). The following bounds use multiplicities in the **whole** input.

* Every type of degree at least two occurs at most \(r\) times by §3. At most one type can have degree three since then it must equal \(P\).
* Every singleton type occurs at most \(2h-1\) times by §5. At most one can occur \(h\) or more times, since two such eigenvalues give the alternating diagonal self-edge in §5. The other singleton types have mass at most \(h-1\le2r\).

For \(b=3\) there are at most two types, with combined mass at most \(2h-1+2r\). For \(b=4\) there are at most three, of combined mass at most \(2h-1+2r+3r\). These estimates remain valid if there is no exceptional singleton since \(2h-1\ge2r\) for \(h\ge r+1\). Adding the large summands gives
\[
 n\le
 \begin{cases}
   7r+2h-6 & (r\text{ even}),\\
   12r+2h-8 & (r\text{ odd}).
 \end{cases}
\]
Above these bounds every loopless input has the injective assignment of §3 or §5. This proves the linear dimension theorem.

[check_windows.py](check_windows.py) tests the complete ratios for all partitions of \(r=2,\ldots,11\) over six fields, on identical short companions, on independently chosen short companions and on consecutive windows in a single larger companion. It uses a fixed seed and compares all ranks of positive powers of the deviation with the requested profile. [Windows.lean](Windows.lean) checks the shear and deviation identities and the counting inequalities. These checks are local and do not formalize the full window lemma.
