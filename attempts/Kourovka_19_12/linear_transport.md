# Arbitrary linear multipliers close to a scalar

**Round 4, paper argument.** Let \(g=cD\in{\rm SL}_n(q)\), \(c\in\mathbb F_q^\times\), and \(r={\rm rank}(D-I)\ge3\). If
\[
                              n\ge100r^2,                                      \tag{1}
\]
the projective class of \(g\) satisfies the inequality for every normal subset. No reality or semisimplicity condition is imposed. The main use in [the large-dimension argument](linear_growth.md) is to cover bounded \(r\), even over the smallest fields. The constants are deliberately loose. The verification of the finite arithmetic is in [check_transport_bounds.py](check_transport_bounds.py).

If \(D\) is unipotent, \(c\) is central in the special group and the much stronger [Round 3 bound](linear_unipotent.md) applies. Henceforth \(D\) has some eigenvalue different from 1. Let \(D_0\) omit just the singleton 1-blocks, and let \(h=\dim D_0\). Then \(r\le h\le 2r-1\), since a block at 1 of length \(k+1\) costs rank \(k\) and at least one dimension of the rank is spent away from 1. In particular \(D\) has a singleton, its full linear class does not split in the determinant slice, and it is **nonprimary**, meaning that its characteristic polynomial has at least two different monic irreducible factors.

## 1. The weighted lists and the upper part of the tree

Use the full labels, scalar group and integer weights from [linear_homology.md, §§1–2](linear_homology.md). Here is precisely what is needed. Take the two lists of rational canonical forms of determinant \(1,\beta=c^{-n}\), respectively, even if \(\beta=1\). An edge means that representatives satisfy \(x^{-1}y\sim D\), where \(\sim\) here denotes full linear similarity. A choice made from the right uses \(D^{-1}\) instead. Centralizer determinants of \(D\) are unrestricted, so these are valid edges after multiplying the second label by \(c\) and projecting. A transport using the prescribed weight at every label suffices. This follows by passing to scalar orbits, dividing the weights by the order of the scalar center, and averaging each edge under full conjugation.

A label is a descending divisibility chain of monic invariant factors with nonzero constant term, summing in degree to \(n\). Its weight is at least one and at most the degree of **each** invariant factor. In particular it is one if there is a linear invariant factor, or if \(q=2\). In the tree a node fixes the tail \(R\) after the first invariant factor. Its top degree \(b\) is \(n\) minus the total degree of \(R\). Its children have tails \((A,R)\) with \(A\) a multiple of the first member of \(R\) (of 1 for empty \(R\)), \(d=\deg A\le b/2\), and their top degree is \(l=b-d\). Before making any matches, each node has equal total weights in both lists unless its top degree equals its first tail degree. In that case it is a leaf. The balance proof in the cited note counts simultaneous power and scalar stabilizers on the top quotient. It works also when the lists coincide.

Call a node **high** if its top degree is at least \(2r\), and **low** otherwise. Two facts about high nodes follow from [Bünger and Nielsen, *A matrix-decomposition theorem for GLₙ(K)*, Thm. 4.2, restated by Nielsen as Thm. 1.3](https://arxiv.org/pdf/2606.17885#page=1). The product of any two invertible cyclic similarity classes contains every nonprimary matrix of the required determinant. We use this published result, independent of the newer main theorem in that preprint.

* Within a high node all opposite labels are joined. On its first factor use the cyclic product theorem with the inverse input class, the requested output class and \(D_0\) padded by identities. This last matrix is nonprimary since \(b\ge2r>h\). Leave the tail unchanged.
* From a high child every residual label can use every opposite parent top \(A Q\) with \(Q\) monic of degree \(l\), of the required nonzero constant and prime to \(A\). Indeed change the child's first factor to a cyclic factor of polynomial \(Q\) by the same theorem. Its sum with the next factor \(A\) is cyclic by coprimality, and \(A Q\) is divisible by the first member of \(R\).

The plan is to match every low label, allowing some high labels to be used. Then process the high nodes from the bottom up. A high child must send the **absolute difference of the remaining totals in its high subtree** up one edge, on whichever side has the excess. Internal matches lower in that subtree do not change this difference. All estimates below are per side. Fractional allocations are allowed throughout.

## 2. The first low labels

Write \(v\) for the number of invariant factors of degree at least two. When \(v<r\) at a low node, the other invariant factors are all \(X-a\) for some \(a\), and occupy at least \(n-(r-1)(2r-1)\) dimensions. Write \(s={\rm rank}(x-aI)\). There is a unique such dominant eigenvalue, and
\[
 s=\sum_i(\deg P_i-1)\le (r-1)(2r-2).
\]
Indeed every \(P_i\) contains \(X-a\). Use only \(h\) singleton \(a\)-blocks and replace them by \(aD_0\), using \(aD_0^{-1}\) in the reverse direction. The dominant eigenvalue is still \(a\), and its rank parameter is now \(s+r\). Both weights are one. A known output determines the input by undoing this multiset change, with \(a\) determined by the output. This is an injection from each side.

Process these labels on both sides in increasing \(s\), skipping used labels. A proposed destination in this stage's source family has strictly higher \(s\), so it has not acted yet. A previous assignment into the same destination is excluded by injectivity. Thus every label of this family is matched. Some of the destinations can lie in high nodes. For later use record the following exclusion rule.

**Avoiding earlier destinations.** Suppose a proposed high output has tail \(R\) and top \(A Q\), with \(\deg Q\ge2r\). Assume \(R\ne\varnothing\). Unless \(R\) ends in a linear factor there is no risk of a first-stage destination, by (1). Otherwise this factor fixes \(a\). From the required multiset of elementary divisors of \(aD_0\) or \(aD_0^{-1}\), subtract those available in \(R\), keeping positive deficits. All remaining requirements must occur as whole elementary divisors in the cyclic top. If all of them divide \(A\), deleting these required divisors from the top still leaves a multiple of \(Q\). In fact for a removed \(p^j\) we have \(j=\nu_p(AQ)\le\nu_p(A)\). Thus even after reversing the first-stage change the minimal degree is at least \(2r\), impossible. The reversal can always delete from \(R\) first since equal elementary divisors are interchangeable. Otherwise fix **one** requirement \(p^j\nmid A\). Any collision forces \(p\mid Q\). Excluding this one prime suffices, including when some requirements could not have occurred at all.

## 3. Merging \(r+1\) companions with a prescribed ratio

All remaining low labels have first \(r\) factors \(P_i\) with degrees \(d_i\ge2\). Write \(A\) for the next factor of degree \(j\ge1\), and \(R\) for the rest. These exist and \(R\ne\varnothing\) by (1). Put \(L=\sum_{i=1}^r d_i\), so \(L\ge2r\). We will keep \(R\) and produce a single cyclic top \(A Q\), \(\deg Q=L\), with at least \(q^{L-r}\) different \(Q\)'s before the exclusion of §2.

The action \(U\) of \(D\) on \({\rm im}(D-I)\) together with the rank \(r\) and ambient dimension determines its similarity class. At 1 all Jordan lengths are shortened by one on that image, and elsewhere nothing changes. Use a basis making \(U\) upper Hessenberg (zeros below the first subdiagonal), for instance consecutive companion bases. Use \(U^{-1}\) in its own such basis in the reverse direction.

Take for \(x\) the transpose companions of \(P_i,A\). Each has ones on the superdiagonal and last row the negatives of the coefficients in ascending order, omitting the leading coefficient. On the first \(r\) companions keep all but the last row of each block. Specify the new last rows by a polynomial matrix \(M(t)\) of size \(r\), where column \(i\) has leading term \(t^{d_i}e_i\), and lower coefficient vectors are the **negatives** of the new entries in these last rows in the corresponding coordinates of block \(i\). Set
\[
 M(0)={\rm diag}(P_i(0))U .
\]
Keep the Hessenberg zeros and take each subdiagonal entry to be its nonzero constant if present, or \(t\) if the constant vanishes. Allow all powers \(1,\ldots,d_i-1\) in the **first row** of column \(i\) to vary freely. Set all unspecified lower coefficients to zero. Leave the \(A\)-block unchanged, adding a single extra entry 1 from its first coordinate to the first changed row. Denote the resulting matrix by \(y\).

Here are the checks.

1. The first coordinate of each old block maps under \(x\) to \(-P_i(0)\) times its last basis vector. Thus \(x^{-1}y-I\) maps into the first-coordinate space of the \(r\) blocks and \(x^{-1}y\) acts there as \(U\). The row difference has rank \(r\). In rows \(2,\ldots,r\) choose in each preceding block the coefficient column of the nonzero subdiagonal monomial. This gives an upper triangular minor with nonzero diagonal, unaffected by subtracting \(x\). The extra column from \(A\) completes the rank. Hence the relative matrix has exactly the prescribed type.
2. The first \(r\) blocks have characteristic polynomial \(Q(t)=\det M(t)\). In \(tI-y\) the unchanged shift rows eliminate each coordinate after the first by the recurrence \(z_{i,k}=t^k z_{i,0}\). These are unit pivots, leaving \(M(t)\) with the sign fixed by monicity. The full characteristic polynomial is \(A Q\). At a nonzero eigenvalue the last \(r-1\) rows of \(M\) are independent, by the subdiagonal. When \(M\) is singular its kernel has dimension one and \(e_1\) is outside its image, since the last \(r-1\) rows already give its rank. At a common eigenvalue this prevents lifting an eigenvector of the \(A\)-block, whose first coordinate must be nonzero. At all other eigenvalues the eigenspace also has dimension one. All matrices are invertible by the constant terms. Thus the whole changed part is cyclic.
3. Let \(e_i'\) be the number of \(t\)'s on the subdiagonal strictly before column \(i\). The first-row cofactor in column \(i\) has degree \(e_i'+\sum_{k>i}d_k\), from its subdiagonal product and its monic trailing principal minor. Multiplying these cofactors by the free powers in their respective columns gives pairwise different degrees. Consecutive intervals are disjoint because \(e_{i+1}'-e_i'\le1\). Expansion along row one is affine in these variables, so the \(q^{L-r}\) choices are distinct. The last cofactor is a nonzero monomial. Varying its multiplier at power 1 alone rules out at most one value for divisibility by any one fixed prime other than \(t\).

Consequently at least \((1-1/q)q^{L-r}\) choices survive §2. Distribute the whole remaining weight of each such source uniformly over its surviving choices. The output is high. No assumption of coprimality with \(A\) was made in this merge.

### Bounding the load of these merges

For one output with top degree \(b\) and tail \(R\) let \(t_0\) be the first tail degree. For fixed \(j\) the possible \(A\)'s are multiples of this tail head. Their count times the maximum input weight is at most
\[
 H_j=\begin{cases}1&j=1,\\ (q-1)q^{j-2}&j\ge2.\end{cases}
\]
For \(q=2\) the weight is one. Otherwise use \(t_0\le q^{t_0-1}\), and for \(j=t_0\ge2\) use \(j\le(q-1)q^{j-2}\). For fixed \(A\) and degrees \(m=d_1\ge\cdots\ge d_r\ge\max(j,2)\), there are at most
\[
 N=\begin{cases}
 1&m=j,\\
 q^{m-j-1}&m>j,\ d_1>d_2,\\
 (q-1)q^{m-j-1}&m>j,\ d_1=d_2
 \end{cases}
\]
possible input chains. The quotient degrees telescope to \(m-j\). If the largest degree is unique its last free constant is determined by the determinant. Otherwise we just require nonzero constants. Hence the total merge load on any one high label is bounded by
\[
       F_q(r,b)=\sum_{L+j=b}\frac{H_j N}{(q-1)q^{L-r-1}},                   \tag{2}
\]
summing the described lists with \(m<2r\). For \(q\ge3\) this upper bound is nonincreasing with \(q\) termwise, by the formulas and \(L\ge m+2(r-1)\).

Write \(P_d(q)=\prod_{i\ge d}(1-q^{-i})^{-1}\). For either field range a bound valid for all \(b\) is
\[
     F_q(r,b)\le P_1(q)q^{1-r}\big(1+(1-q^{-(r-1)})^{-1}\big).             \tag{3}
\]
Indeed \(m\) is fixed by the other degrees and \(b,j\). For \(j=1\) use \(N\le(q-1)q^{m-2}\), and for \(j\ge2\) use \(N\le q^{m-j}\). The summand is at most \(q^{r-1-\sum_{i\ge2}d_i}\). Summing the nonincreasing remaining degrees starting at \(\max(2,j)\) costs at most the partition product after subtracting this minimum. Sum the geometric series in \(j\ge2\).

Over \(\mathbb F_2\) make the choices up to this point invariant under swapping sides and inverting all labels. This is possible because reversing and inverting a multiplication edge preserves the ratio class up to conjugacy. Take the right-to-left choices to be the images of the left-to-right choices, including all fractions. The first stage is ordered by an inversion-invariant rank. The exclusions on the second side are transported with the first side, and the above load bounds apply by inversion. If \(D\sim D^{-1}\) over this field, use just swapping sides instead. In this case the high labels have identical remaining margins and can match internally as soon as (2) is at most one.

## 4. The menus for high children

Consider a high child with tail \(T=(A,R)\), \(R\ne\varnothing\), \(d=\deg A,\ l=b-d\ge\max(d,2r)\). For \(l>d\) offer the parent tops \(A Q\) of §1 with every prime factor of \(Q\) of degree **greater than \(d\)**. Exclude the one possible prime of §2. If it matters its degree is at most \(h<2r\le l\). When \(l=d\) take \(Q\) irreducible different from \(A\). These choices also avoid §2. They may use labels fractionally occupied by §3, and we will budget for that.

Normalize menu sizes and subtree imbalances by \(q^{l-1}\). The menu has normalized size at least \(1/K_d\), where
\[
 K_d=2d+2\quad(q\ge3\text{ or }q=2,\ d\ge4),\qquad K_3=9\quad(q=2).
\]
Over 2 no smaller \(d\) will need a menu.

Here are details of the estimate. In each degree \(i\ge3\) there are at least \(q^{i-1}/i\) irreducibles of prescribed determinant, by the norm-fiber argument in [linear_homology.md, §3](linear_homology.md). At \(l=d\ge6\) one deletion still leaves the asserted bound.

For \(d=1,\ q\ge3,\ l\ge6\), exclude all nonzero rational roots. Inclusion-exclusion truncated after three terms, then removal of multiples of at most one prime of degree at least two and less than \(l\), leaves at least
\[
 1-\frac{q-1}q+\frac{\binom{q-1}2}{q^2}-\frac{\binom{q-1}3}{q^3}-\frac1{q^2}
 \ \ge\ \frac14
\]
of the prescribed-constant polynomials. Each fixed divisor of degree \(u<l\) costs exactly a fraction \(q^{-u}\).

For \(d\ge2,\ l>d\) in the listed ranges, fix the ban, if present, throughout the following induction. Write \(f_k\) for the minimum normalized count over determinants in degree \(k>d\), and \(a_i=i\,\#\{\text{allowed primes of degree }i\}/q^i\) for \(i>d\). Write \(u_i=i/q^{i-1}\) if the ban has degree \(i>d\), and zero otherwise. Counting each distinct prime divisor with its degree, with total at most \(k\), gives
\[
       k f_k\ \ge\ 1-u_k+\sum_{i=d+1}^{k-d-1} a_i f_{k-i}.                \tag{4}
\]
The first term uses irreducibles of degree \(k\). For the others, the chosen prime specifies the constant required in the complementary polynomial.

We prove \(f_k\ge1/K_d\). For \(d<k\le2d\) use \(1/k-q^{1-k}\ge1/K_d\). For \(q\ge3\) it suffices that \(3^{k-1}\ge k(k+2)/2\) for \(k\ge3\). For \(q=2\) this comparison with \(2^{k-1}\) holds from \(k=6\) onward, and \(k=4,5\) work directly with the indicated \(K_d\). For \(k\ge2d+1\), it suffices by (4) and induction that
\[
             \sum_{i>d}(1-a_i)+K_d u_k\le K_d-(2d+1).
\]
The proper subfields in the first term cost at most \(\sum_{f\ge1}\sum_{m\ge2,\,mf>d}q^{-(m-1)f}\). For \(q\ge3,d\ge2\) this is at most \(1/6+3/16\), separating \(f=1\). For \(q=2,d\ge4\) it is at most \(1/8+1/12+(8/7)/4\), separating \(f=1,2\). For \(q=2,d=3\) use \(1/4+1/3+(8/7)/4\). If \(u_k=0\) the extra cost of the ban is at most \((d+1)q^{-d-1}\). Otherwise its cost **including** \(K_d u_k\) is at most \((2d+1)(q^{-1}+K_d)q^{-2d}\), decreasing with \(d\) in the first two ranges. The displayed bounds sum to at most 1 in the first two cases and at most 2 in the last. This proves the menu estimate even in smaller degrees affected by the ban.

**Overlap.** For a fixed parent top there is at most one offering child per \(d\). For \(l>d\), \(A\) is exactly the part in primes of degree at most \(d\). When \(l=d\), a double use would require two distinct irreducibles of degree \(d\) both divisible by the first factor of \(R\), impossible. If two degrees occur, \(d<d'\), all factors of degree at most \(d\) belong to the second mark, and it must contain an additional prime of degree greater than \(d\). Hence
\[
                                 d'\ge2d+1.                               \tag{5}
\]
For a child of normalized imbalance \(B\), uniform splitting among its offered tops costs at most \(K_d B\) on each label.

## 5. Charging high subtrees

At \(T=(A,R)\) fix \(l=n-\deg T\), with \(\deg T\) denoting the sum of the tail degrees. A descendant has a prefix \(B_1,\ldots,B_k\) of total degree \(l\) before \(T\), with all \(B_i\) divisible by \(A\). Put \(m=\deg B_1,\ u=l-m\). We count only high descendants unless explicitly counting their low preimages. For given prefix degrees there are at most \(q^{m-d}\) possibilities, by the quotient count. All bounds on imbalance can use a **one-sided** count. In particular the absolute difference of two nonnegative quantities is bounded by their maximum.

Here are three ways of bounding this difference after the low stages.

* One can count the entire high subtree on either side. When \(T\) contains a linear invariant factor, every weight is one.
* Alternatively, use the original imbalance of the high nodes and the losses to the two low stages. Only leaves can contribute to the original imbalance. For \(l>d\) and top \(m>d\), a high leaf has at least two equal leading factors, so \(u\ge2r\). For \(q=2\) the original imbalance always vanishes.
* A loss to a merge of §3 can be charged to its low source **in the same subtree**. Its prefix before \(T\) starts with the \(r+1\) merged factors, all divisible by \(A\), the first \(r\) of degree at least two. Thus \(u\ge(r-1)\max(2,d)+d\) for that low source, and at least \(r\) parts occur after its leading degree in the prefix. Counting the entire source weight covers fractional losses. A loss to §2 is possible only when \(T\) has a linear invariant factor.

### 5.1 Fields of order at least three

Let \(p(i)\) be the partition numbers. We use
\[
 P_1(3)<1.79,\qquad \sum_{i\ge5}p(i)3^{-i}<.057,\qquad
 \sum_{i\ge6}p(i)3^{-i}<.029 .
\]
These and the following arithmetic bounds are checked in [the rational verifier](check_transport_bounds.py). Bound the reciprocal product starting at index 16 by the reciprocal of \(1-\sum_{i\ge16}q^{-i}\).

First suppose \(T\) has a linear factor. For \(d\ge2\) count the whole high subtree. For \(m>d\), if the largest prefix degree occurs \(j\) times, the determinant gives at most \(j q^{m-d-1}\) choices. Indeed the quotient after the first \(j\) equal factors occurs with power \(j\) in the determinant and has positive degree. Given the smaller degrees in the partition of \(u\), the leading degree is fixed. To account for \(j-1\) count the multiplicities of **all** parts at least 6 in this partition, since \(m\ge2r\). Their weighted sum over partitions costs at most \(P_d(q)\sum_{i\ge6}(q^i-1)^{-1}\). Thus for \(d=2,\ldots,5\) the normalized count is bounded by
\[
     q^{-d} P_d(q)\left(1+\sum_{i\ge6}(q^i-1)^{-1}\right).
\]
The product with the parenthesis is at most \(1.2\) at \(d=2\), and at most \(1.07\) for \(d\ge3\). For \(d\ge6\) use \(q^{1-d}P_d(q)\) directly, allowing \(m=d\).

At \(d=1\), all of \(T\) consists of \(X-a\). Count the leaves and the merge sources together, using their disjoint ranges of \(m\). Their normalized count is at most \(\sum_{u\ge5}p(u)3^{-u}\) since \(d=1\) and \(u\ge5\). For a loss to §2 the whole inserted multiset of \(aD_0\) or \(aD_0^{-1}\) must be in the prefix. Removing it gives an injective map into labels of size \(J=l-h\ge1\) with a specified determinant. There are at most \(2q^{J-1}\) such labels. Indeed for leading degree \(J-t\) the quotient count gives, after division by \(q^{J-1}\), at most \(p(t)3^{-t}\min(2,1+\lfloor t/(J-t)\rfloor)\). This uses at most \(\min(q-1,j)\) choices for the constrained constant in the case of \(j\) equal leaders. For \(t\ge2\) use \((q-1)q^{-t}\le2\cdot3^{-t}\), and for \(t=1\) use \(j\le2\). Sum directly for \(J\le11\). For \(J\ge12\) a repetition requires \(t\ge6\), giving at most \(1.79+.029\). Hence the normalized disjoint loss at \(d=1\) is at most \(2/27\).

Consequently the following are upper bounds on the **charges** \(K_d B\) with a linear factor in \(T\).
\[
 c_1=4(2/27+.057),\quad c_2=.8,\qquad
 c_d=(2d+2)1.07\cdot 3^{-d+\mathbf1_{d\ge6}}\quad(d\ge3).
\]
Under (5) their sum is at most \(.87\). For a chain starting at 1 use \(c_1+c_3+c_7+\sum_{i\ge15}c_i\), using \(c_3\ge c_i\) for all \(i\ge3\). Starting at 2 use \(c_2+\max(c_5,c_6)+\sum_{i\ge11}c_i\). Larger starting degrees cost less. If \(b-2r\le2\) the bound is \(.8\), and if \(b-2r\le4\) one can use \(\max(.8,c_1+c_3)\).

If \(T\) does not have a linear invariant factor, \(d\ge2\) and the weights are at most \(d\). For \(d\le5\) count only high leaves and low merge sources. Both have \(u\ge6\), so their total charge is at most \(d(2d+2)3^{1-d}\cdot.029\). For \(d\ge6\) use the entire subtree with charge at most \(1.07d(2d+2)3^{1-d}\), allowing a high leaf with \(l=d\). Summing the first four bounds and then the latter at 6 and at all indices from 13 onward gives less than \(.65\), using (5). This linear-factor distinction is common to the children of any fixed nonempty \(R\), since every \(A\) is divisible by its first member and the final factor of \(T\) is the final factor of \(R\).

### 5.2 The field of order two

For a tail fixed by inversion, swapping sides and inverting identifies the two residual high lists in its subtree with their remaining masses. Thus such a tail has **zero** imbalance. This includes all \(d\le2\), and \(d=3\) with a linear invariant factor. In degree three the only non-self-reciprocal possibilities are irreducible cubics. A direct disjoint loss is impossible with such a tail. As above, if \(D\) is real the swap without inversion suffices everywhere.

For \(d\ge3\), the normalized losses to merges alone are at most
\[
              M(d,r)=2^{1-d}\frac{(7/2)2^{-rd}}{1-2^{-d}} .
\]
Indeed in the source prefix at least \(r\) parts after its first have size at least \(d\). With exactly \(k\ge r\) such parts the sum of \(2^{-u}\) is bounded by \(2^{-kd}P_1(2)\), using \(P_1(2)<7/2\). The original high lists were identical. At \(d=3\) we may therefore charge at most \(9M(3,3)<.02\).

For \(d\ge4\) the entire normalized high subtree has size at most \(2^{-d}P_d(2)\) if \(d<6\), or \(2^{1-d}P_d(2)\) otherwise. Here \(m>d\) permits fixing a nonzero constant, and the latter estimate includes \(m=d\). Put
\[
 C_d=\frac{(2d+2)2^{-d+\mathbf1_{d\ge6}}}{1-2^{1-d}} .
\]
These charges use \(P_d(2)\le(1-2^{1-d})^{-1}\). For \(r\ge6\), (5) gives a total less than \(.8\), the largest bound starting at 4 with \(C_4+C_9+\sum_{i\ge19}C_i\). For \(r=4,5\) a chain starting at 5 or above costs less than \(.5\), and a chain starting at 3 costs less than \(.5\) also. We detail the needed improvements.

* For \(r=4,5,\ d=4\), a tail not fixed by inversion that can be hit by §2 must have \(A=(X+1)p\) with \(p\) an irreducible cubic. Indeed the chain ends in a linear member, and all other possibilities and their divisors are self-reciprocal. Let \(E\) be the deficits remaining after subtracting \(T\) from the inserted multiset, as in §2. If every member of \(E\) divides \(A\), only \(p\) could be lost from the top, since the insertion has no singleton 1-block. For the minimal degree to decrease, one copy of \(p\) in \(A\) and one in the top would both have to be deleted. This needs rank at least six. Otherwise a fixed prime must divide \(B_1/A\), where \(B_1\) is the top of the high prefix. Here \(m-d\ge4\). Among the \(2^{m-d-1}\) polynomials of this degree and nonzero constant at most half are divisible by that prime, including when the prime has full degree. For a prefix of length one this gains the factor \(1/2\). For all longer prefixes we keep the full quotient count, since the number of divisor chains could depend on the top. They cost at most \(2^{-4}(P_4(2)-1)\) in normalized units.
* For \(r=3\) and \(D\) nonreal, \(D_0\) is one irreducible cubic. Indeed an irreducible quadratic is self-reciprocal, as are unipotent blocks. A loss to §2 must have that cubic (or its reciprocal on the other side) absent from \(A\), since deleting one copy must lower the minimal degree. It must divide \(B_1/A\) and cannot divide \(B_2\) when present, since otherwise a copy survives. To see the latter assertion, a deletion that reduces the minimal degree must delete a **whole elementary divisor equal to that cubic** from the unique maximal block at this prime. Thus the cubic divides the top quotient \(B_1/B_2\), taking \(B_2=A\) when necessary. The quotient choices for given degrees cost at most \(2^{m-d-3}\), giving charge at most \((2d+2)2^{-d-2}P_d(2)\) for \(d\ge4\).

Including the losses to merges, the first charge for \(r=4,5\) is at most \(10(2^{-5}+2^{-4}/7+M(4,4))\). Together with the chain starting at 9 the sum is less than \(.5\). For \(r=3\) the cubic estimate plus \(K_d M(d,3)\), using (5), gives a total less than \(.3\).

### 5.3 Combining the charges

The following are separate upper bounds for merges and high children on a single parent label. The finite values of (2) are enumerated with integers and rational numbers. For the remaining \(r\)'s use (3).

| Field | Rank | Maximal merge bound | High charges |
|---|---:|---:|---:|
| 2 | 3 | \(5/8\) | \(<.3\) |
| 2 | 4 | \(53/128\) | \(<.5\) |
| 2 | 5 | \(129/512\) | \(<.5\) |
| 2 | 6 | \(569/4096\) | \(<.8\) |
| 2 | \(\ge7\) | \(<.12\) | \(<.8\) |
| \(\ge3\) | 3 | \(1/6\) | \(\le.87\), with the smaller bounds of §5.1 at small \(b\) |
| \(\ge3\) | 4 | \(1/18\) | \(\le.87\) |
| \(\ge3\) | \(\ge5\) | \(<.05\) | \(\le.87\) |

The row \(q\ge3,r=3\) requires the joint check, since the two separate maxima would sum to more than one. At \(b=8\) use \(.8\), at 9 and 10 use \(\max(.8,c_1+c_3)\), and above 10 the merge bound is at most \(23/243\). The script tests every \(b\) with a nonzero merge bound. Thus the sum is less than one in every case. A label of weight at least one can accommodate these fractional loads. All menus exclude first-stage reservations.

## 6. The root and completion

No low stage can directly use a root label. At the root \(l=n-d\ge n/2\). For each child use irreducible \(Q\) of degree \(l\), distinct from \(A\) if \(l=d\). These lists are disjoint for different children when \(l>d\) by the unique factor of degree greater than half. At \(l=d\) each top belongs to at most two lists. There are at least \(q^{l-1}/l-1\) choices per child.

All labels removed in the low stages have minimal degree at most \((r+1)(2r-1)\) by construction, less than \(l/2\) by (1). A high leaf in the subtree, other than the child itself when \(l=d\), has prefix top at most \(l/2\). The one-sided count of these exceptional labels is at most \(l p(l)q^{l/2}\) by quotient counting and the weight bound. The extra possible leaf costs at most \(l\). These demands fit even at half capacity. For example \(p(l)\le e^{3\sqrt l}\) follows by evaluating the partition product at \(e^{-1/\sqrt l}\), using \(\sum k^{-2}<2\). For \(l\ge450\), \(2(l p(l)q^{l/2}+l)<q^{l-1}/l-1\), as follows at 450 with \(q=2\) and then by logarithmic differentiation of the exponential bound.

Process the high nodes with these allocations. At each node the remaining labels on opposite sides use their complete internal relation to match as much as possible. This leaves exactly the excess already bounded for transfer to the parent. The total weights on the original two lists agree since multiplication by \(c\) identifies the determinant slices compatibly with the scalar and full conjugation actions. Removing edges always removes equal mass from both sides. There is therefore no final excess at the root. This proves the claim by the projection in §1.

The argument uses the exact tree weights from Round 2, the unipotent case from Round 3, and the quoted cyclic product theorem. The matrix and arithmetic checks accompany the proof. They do not formally verify the group-theoretic or infinite estimates.
