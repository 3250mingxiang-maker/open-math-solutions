# Every cyclic target in the projective special linear groups

**Round 4 theorem, paper argument with finite checks.** For every \(n\ge4\) and every prime power \(q\), a target having a cyclic lift \(g\in{\rm SL}_n(q)\) satisfies the original inequality for every normal subset of \({\rm PSL}_n(q)\). Cyclic here means having a single invariant factor. This includes split classes, irreducible lifts and regular unipotents. The smaller simple dimensions were already covered, as recorded in [the main report](solution.md). This proof is independent of the noneffective threshold in [linear_growth.md](linear_growth.md).

We work with the symmetric graph on **actual projective classes** in §1 of the main report, so that \(X,Y\) are adjacent if their product contains the specified target class. A full label is a similarity class in the full linear group. Call a lift **split** if its full label breaks into more than one special linear class. By [the centralizer calculation](linear_homology.md), the number of these classes is the gcd of \(q-1\) and the elementary-divisor exponents. We use this definition before identifying central translates. Being split, cyclic or primary is unaffected by such translation or by inversion. Primary means that there is only one irreducible prime in the characteristic polynomial.

## 1. Which edges suffice

Use the following subsets of the class set \(V\), including the identity in the counts.

* \(T\) consists of the unsplit cyclic classes.
* \(U\) consists of all primary or split classes. Set \(A=U\setminus T\).
* \(E\subseteq T\setminus U\) consists of cyclic classes having a simple ground-field eigenvalue. The exponent one implies nonsplitting, and \(n>1\) implies nonprimarity.

We will check the three inequalities
\[
          |V|\le2|T|,\qquad 2|U|\le |V|,\qquad |A|\le |E|.              \tag{11}
\]
Some small groups are verified directly instead.

Every vertex outside \(U\) is adjacent to every member of \(T\). Indeed the product of two nonsingular cyclic full classes contains any nonprimary matrix with the right determinant, by [Bünger–Nielsen, Theorem 4.2, restated as Theorem 1.3 here](https://arxiv.org/pdf/2606.17885#page=1). Use the target and the inverse of the member of \(T\) as the two cyclic classes. Both other vertices are unsplit, so simultaneous conjugation can put the target in the specified special class. This reasoning applies even if \(g\) splits. All elements of \(T\setminus U\) have loops.

Interchange the identity and the target. For odd \(q\) and even \(n\) we may also need to interchange the two split projective classes of unipotent type \(2^{n/2}\) with distinct available neighbors. This is done in §2. Each pair removed contains a member of \(A\) and hence of \(U\), and at most one member of \(T\) or \(E\). Therefore (11) survives restriction to the remaining vertices. By §2 each remaining member of \(A\) is adjacent to **all** remaining members of \(E\).

For an independent set \(I\) in the remaining graph there are just three possibilities, with all sets now restricted to the remaining graph.

1. If \(I\) meets the complement of \(U\), its neighbors contain \(T\), so \(I\) avoids \(T\) and \(|I|\le |V|-|T|\le |T|\).
2. If \(I\subseteq U\) meets \(T\), its neighbors contain \(V\setminus U\), of size at least \(|U|\).
3. Otherwise \(I\subseteq A\). If it is nonempty its neighbors contain \(E\), of size at least \(|A|\).

Thus the independent-set criterion applies. The finite set argument and the effect of the swaps have Lean proofs in [CyclicHall.lean](CyclicHall.lean).

## 2. Controlling the special class in a cyclic factorization

For \(X\in A\) other than the identity, fix a lift \(M\) in its chosen special class. For \(Y\in E\) the required factorization is
\[
                   M=C H,\qquad C\sim g,\qquad H\sim Y^{-1},            \tag{12}
\]
where \(C\) must be in the prescribed special class. Use a determinant-one lift of \(Y^{-1}\). Its full class is unsplit and contains \(D\oplus[\delta]\) with \(D\) cyclic and \(\delta\) not an eigenvalue of \(D\). In full similarity (12) follows from [Bünger–Nielsen, Theorem 1.2, with Nielsen's short proof in §2](https://arxiv.org/pdf/2606.17885#page=3). This suffices if \(M\) or \(g\) is unsplit, since the other one's class can then be chosen by simultaneous conjugation. In particular this suffices over the binary field.

Here are details of the extra determinant control when both split and \(m(M)\), the degree of the largest invariant factor, is \(d\ge3\). We adapt the indicated proof. Write \(m=n-1\). Work in an initially unrestricted basis for \(M\), in which
\[
                    M=\begin{pmatrix}S&q_0\\ p&\rho\end{pmatrix}.
\]
We may prescribe the upper left corner of size \(d-1\) of the largest cyclic summand to be any cyclic matrix of that size, up to similarity. In a transpose companion basis, conjugating by a matrix with diagonal blocks \(I_{d-1},1\) and arbitrary lower left row supplies an arbitrary last row in that corner. Put the omitted coordinate last in the whole basis. Choose this corner with polynomial \(tF(t)\), with \(F\) invertible at zero of degree \(d-2\) and having a simple nonzero rational root. For example take \(F=(t-a)(t-b)^{d-3}\) for distinct \(a,b\ne0\), available since \(q\ge3\). Consequently \(S\sim[0]\oplus Q\) for \(Q\) invertible, and \(S\) has a one-dimensional invertible direct summand. In particular, matrices commuting with \(S\) and fixing \(\ker S\) pointwise have arbitrary determinant, by scaling just that summand.

We give the linear algebra putting \(S\) in the form \(N D\), where \(N\) is the lower nilpotent shift of size \(m\), and \(D\) may be replaced by a similar matrix. Up to similarity write \(Q=LU\) with \(L,U\) invertible lower and upper triangular. Indeed choose a first basis vector \(v\) and a functional \(f\) with \(f(v)=1\) and \(f(Qv)\ne0\). These requirements are compatible even if \(v\) is an eigenvector. Complete the basis in \(\ker f\) and proceed by induction on the invertible Schur complement, conjugating on the complement. This gives nonzero Gaussian pivots. Take the \(m\)-square matrices
\[
                 N'=\begin{pmatrix}0&0\\ L&0\end{pmatrix},\qquad
                 D'=\begin{pmatrix}0&U\\ \gamma&v_0\end{pmatrix},
\]
where the columns in the first matrix are grouped as \(m-1,1\) and in the second as \(1,m-1\). Then \(N'D'=[0]\oplus LU\). The strictly lower triangular \(N'\) has nonzero subdiagonal, hence is similar to \(N\). The top \(m-1\) rows of \(D'\) have zero entries to the left of the superdiagonal and nonzero superdiagonal. The first coordinate row and its first \(m-1\) iterates are a basis by triangularity, independent of the last row. Its next iterate depends bijectively on that row, so the last row can prescribe the cyclic polynomial of \(D\). The nonzero constant forces \(\gamma\ne0\). Conjugate both matrices together to make \(N'=N\), then use the resulting basis for \(S\).

In these coordinates put \(r=pD^{-1}\). We have \(r_m\ne0\) since \(M\) is invertible and \(D^{-1}e_m\) spans \(\ker S\). Take
\[
                  C=\begin{pmatrix}N&b\\r&\sigma\end{pmatrix}.
\]
Its polynomial is \(t^m(t-\sigma)-\sum_{i=0}^{m-1}rN^ib\,t^{m-1-i}\). Since \(r,rN,\ldots,rN^{m-1}\) form a basis, choose \(b,\sigma\) to give the target polynomial. The last coordinate row and its iterates through power \(m\) form a basis of determinant \(\pm r_m^m\). Indeed after clearing their last entries the rows after the first reduce by unit triangular operations to \(r,rN,\ldots,rN^{m-1}\). Thus \(C\) is cyclic. The first \(m\) columns of \(M\) are those of \(C\) times \(D\), so \(C^{-1}M\) is block upper triangular with diagonal \(D,\delta\) by determinants. It lies in the required class because \(\delta\) is not an eigenvalue of \(D\).

Finally change the current basis on the first \(m\) coordinates by any \(T_0\) centralizing \(S\) and fixing \(\ker S\) pointwise. Keep the numeric \(N,D\) unchanged. Then \(p\) becomes \(pT_0\) and \(r_m\) stays fixed. Redo the last-column choice. The resulting coordinate matrices \(C\) have identical polynomial and identical determinant of their row Krylov bases, hence are special-linearly conjugate **in those coordinates**, by comparison with the same companion matrix. In the original coordinates the basis determinants differ by \(\det T_0\), which was arbitrary. This realizes every required special class of \(g\) while keeping the original \(M\) fixed. This determinant step is essential to (12).

### The exceptional split matrices with minimal degree two

Here all elementary-divisor exponents have a common divisor with \(q-1\) greater than one. A largest invariant factor of degree two must be \((t-a)^2\), and so must every other factor. Thus \(n=2k\), \(q\) is odd, \(a^n=1\), and projectively there are exactly two such classes. Indeed after scaling to \(a=1\) there is no nontrivial scalar stabilizer, and the centralizer determinants are the squares.

Use a basis making the fixed target a lower-shift companion \(G\), so \(G e_j=e_{j+1}\) for \(j<n\). Place the inverse input as
\[
              X_B=\begin{pmatrix}I_k&B\\0&I_k\end{pmatrix},
              \qquad B\in{\rm GL}_k(q).
\]
The two determinant square classes of \(B\) give the two desired classes, possibly interchanged by the fixed basis choice, by conjugating \(X_I\) with \({\rm diag}(B,I_k)\). We need neighbors of each such input. Use \(G X_B\), which is special-linearly conjugate to \(X_B G\).

Take the first \(k-1\) columns of \(B\) to be \(e_1+b e_k,e_2,\ldots,e_{k-1}\), with \(b\) arbitrary. The trace of \(G X_B\) is \({\rm tr}(G)+b\), and the last column of \(B\) has \(q^{k-1}(q-1)/2\) choices in either square class. For fixed \(b\), these choices give different characteristic polynomials. The product is upper Hessenberg with subdiagonal ones, and its first \(n-1\) columns are fixed. The column Krylov basis starting at \(e_1\) is unit triangular and independent of the last column. The next iterate is affine with invertible linear part in that column. Thus the polynomial recovers the column. Distinct \(b\)'s give different traces.

This gives at least \(q^k(q-1)/(2\gcd(n,q-1))\) projective neighbors per exceptional vertex. This exceeds five for \(k\ge3\) or for \(k=2,q\ge5\). The case \((n,q)=(4,3)\) has a direct earlier certificate. Avoid the identity, the target, the two exceptional vertices and the already chosen partner, at most five exclusions. These swaps remove one member of \(A\) per pair at least. No directional assumption on the class of \(g\) was used.

[The local verifier](check_cyclic_orientation.py) checks the factorization after the corner has been put into the form \(ND\), including the coordinate change back to a fixed matrix and the determinant of each row Krylov basis. It also checks the exceptional products by their column Krylov bases, distinguishing the two determinant square classes. The [saved run](cyclic_orientation.log) contains 2,240 factorizations and 24,024 exceptional products. This tests the identities on concrete matrices. It does not enumerate every possible starting corner.

## 3. Capacities

Put \(z=\gcd(n,q-1),\ Q_0=q^{n-1}\). In this section a set is counted in units \(z/Q_0\) per actual projective class. By [the weight formula](linear_homology.md), this is the same as summing \(w/Q_0\) over full labels of determinant one, where
\[
    1\le w=he/v\le he,\qquad
    e=\gcd(q-1,\text{elementary-divisor exponents}),\quad
    h=|\text{scalar stabilizer}|.
\]
Here \(v\) is the order of the subgroup of translations of the special classes induced by the stabilizer. Write \(K,T_*,U_*,A_*,E_*\) for the normalized counts of \(V,T,U,A,E\), respectively. There are \(Q_0\) cyclic full labels with the prescribed constant, so \(K\ge1\).

First suppose \(q\ge3\). In the upper bounds below we can drop divisibility requirements by \(q-1\), since all terms are nonnegative. Write \(J_a(d)=d^a\prod_{p\mid d}(1-p^{-a})\) (product over primes) and \(\phi=J_1\).

**Total and cyclic counts.** We use
\[
 K \ \le\ \frac q{q-1}\sum_{hd\mid n}\phi(h)J_2(d)q^{n/(hd)-n},
 \qquad
 T_* \ \ge\ 1-\sum_{d\mid n,\ d>1}d q^{n/d-n}.                         \tag{13}
\]
For the first bound expand the scalar stabilizer order as the sum of \(\phi(h)\) over its divisors in \(w\le he\). Labels fixed by the subgroup of order \(h\) have factors \(P_i(t)=L_i(t^h)\). These are in bijection with chains of dimension \(n/h\) with one prescribed determinant, including the possible sign change. Substitution preserves the gcd of elementary exponents since \(h\) is prime to the characteristic and the polynomials have nonzero constant. The sum of the splitting numbers \(e\) is the number of special conjugation orbits in this determinant coset. That number is at most \(k({\rm SL}_{n/h}(q))\), where \(k\) denotes class number. Indeed Burnside's orbit formula sums, over elements of the special group, the number of commuting elements in the coset. Each summand is either zero or the corresponding centralizer size in the special group. Now apply [Macdonald's formula as given by Fulman–Guralnick, §3.2, and Proposition 3.5](https://arxiv.org/pdf/0902.2238#page=10),
\[
 k({\rm SL}_b(q))=\frac{1}{q-1}
       \sum_{d\mid\gcd(b,q-1)}J_2(d) k({\rm GL}_{b/d}(q)),\qquad
 k({\rm GL}_a(q))\le q^a .
\]
For the second bound in (13) simply discard from the \(Q_0\) cyclic polynomials all proper \(d\)-th powers with \(d\mid n\). At most \(d\) constants are possible for the root, and each surviving label has weight at least one.

**Small sets.** Define
\[
\begin{split}
 S_0&=4\sum_{hd\mid n,\ d>1}\phi(h)\phi(d)d q^{n/(hd)-n},\\
 P_0&=\frac q{q-1}\sum_{b\mid n}p(k)k
             \sum_{h\mid b}\frac{\phi(h)}{b/h}q^{b/h-n},
                    \qquad k=n/b \text{ in the summand}.
\end{split}                                                               \tag{14}
\]
Then \(A_*\le U_*\le S_0+P_0\). For a split label use \(e\le2\sum_{d\mid e,\,d>1}\phi(d)\), and expand the scalar stabilizer as before. For the simultaneous conditions the factors have the form \(L_i(t^h)^d\) as in [the earlier tree count](linear_homology.md). The chain of dimension \(n/(hd)\) has at most \(d\) possible determinants. In dimension \(a\) at one determinant there are at most \(2q^{a-1}\) full labels by [the partition estimate in §5.1](linear_transport.md). This gives \(S_0\).

For primary labels it suffices to count the unsplit ones, so the weight is just the scalar stabilizer order. Write the prime degree as \(b\), and the partition of exponents as a partition of \(k=n/b\). If the prime is invariant under scalars of order \(h\), it is \(F(t^h)\) with \(F\) itself irreducible of degree \(b/h\). Its constant has at most \(k\) possibilities from the determinant. The number of irreducibles of degree \(j\) at a prescribed nonzero constant is at most \((q^j-1)/(j(q-1))\), by counting norm fibers. This proves the bound \(P_0\).

Finally
\[
                 E_*\ge (q-1)/(2q).
\]
For each nonzero rational root there are \((q-1)q^{n-3}\) polynomials with this root simple. For any two prescribed distinct roots there are at most \(q^{n-3}\) divisible by both. Subtract the pair intersections and use weights at least one. This works for \(n\ge4\).

**Uniform range and finite checks.** For \(4\le n\le255\) the rational arithmetic in [check_cyclic.py](check_cyclic.py) verifies that the first upper bound of (13) is at most twice its lower bound and that \(S_0+P_0\le(q-1)/(2q)\), for the following lower cutoffs.

| Dimension | 4 | 5–6 | 7–8 | 9–255 |
|---|---:|---:|---:|---:|
| Evaluate bounds at \(q=\) | 11 | 6 | 4 | 3 |

All upper bounds decrease and all lower bounds increase with \(q\), so no field structure at the cutoff is required. These tests imply (11), using \(K\ge1\). For the remaining fields of order at least three, the program enumerates all determinant-one labels for \(n=4,\ q=4,5,7,8,9\), \(n=5,6,\ q=3,4,5\) and \(n=7,8,\ q=3\). It tests (11) directly, with exact weight
\[
         h\,\gcd\left(e,\frac{q-1}{h}\sum_i \binom{\deg P_i}{2}\right)
\]
from the action on the power bases. See [the full counts](cyclic_run.log). For example \((4,5)\) gives \((|V|,|T|,|U|,|A|,|E|)=(49,30,23,14,15)\). The remaining \((4,3)\) has all 29 target classes covered by the [Round 2 direct certificate](matrix_run.log).

Over \(\mathbb F_2\) there is no splitting or scalar quotient. All \(Q_0\) cyclic labels count towards \(T\), and \(K\le2\) by the cited full linear class bound. For \(11\le n\le255\) the program checks that
\[
              \sum_{b\mid n} p(n/b) I_b\le 2^{n-3},
              \qquad \sum_{b\mid j}b I_b=2^j-1,
\]
where \(I_b\) counts degree-\(b\) irreducibles other than \(t\) by partitioning the nonzero elements of each extension by their exact degree. The left side is the entire primary count, while the right side is exactly the number of cyclic polynomials with a simple root 1. Thus (11) holds. Dimensions through ten are checked in §4.

For \(n\ge256\) all fields are covered by crude bounds. The nonleading terms of (13)–(14), including the loss from 1 for \(T_*\), cost at most
\[
                       8 n^5 e^{3\sqrt n} 2^{-n/2}<1/100
\]
in each bound, also for \(S_0+P_0\) combined. Indeed there are at most \(n^2\) index pairs, the totient factors and other integer multipliers in a term are at most \(n^3\) in product, and \(p(k)\le e^{3\sqrt n}\). All terms except \(hd=1\) in the total count or \(b=n,h=1\) in the primary count lose at least \(n/2\) in the exponent. The numerical inequality holds at 256 using \(e<11/4\), and the logarithmic derivative is negative thereafter. Thus for \(q\ge3\) use \(K\le1.5+.01,\ T_*\ge.99,\ U_*\le 2/n+.01\). For \(q=2\) keep \(K\le2,\ T_*=1\) and the same primary bound. This completes the capacity checks.

## 4. Direct binary verification, all targets through dimension ten

[The C++ verifier](binary_classes.cpp) treats \({\rm GL}_n(2)={\rm SL}_n(2)={\rm PSL}_n(2)\), \(4\le n\le10\), including **noncyclic targets**. It builds the full set of rational canonical forms twice, once by multiplying monic quotients starting at the smallest factor and once by testing polynomial divisibility starting at the largest. The two lists agree, with no duplicates.

For each target representative \(G\), sampled invertible changes of basis \(P\) supply candidates \(B=X^{-1}PGP^{-1}\) for every input representative \(X\). The candidate search classifies by characteristic polynomial after Hessenberg reduction, then by nullities. It adds both orientations to the graph and tries to find a perfect matching, stopping with a failure if the bounded search is exhausted. Sampling alone supplies no conclusion.

For every selected edge the final check verifies invertibility of \(P\), the conjugation identity, the exact product \(XB=PGP^{-1}\), and the label of \(B\) independently of the search classifier. For prescribed factors \(L_i\), each prime \(p\mid L_1\), and \(1\le j\le \nu_p(L_1)\), it checks
\[
                 \dim\ker p(B)^j = \sum_i\deg\gcd(p^j,L_i).
\]
Consecutive differences divided by \(\deg p\) determine the numbers of blocks of length at least \(j\). The final nullities sum to \(n\), excluding any other blocks. Reversed edges hold by conjugacy of \(BX\) and \(XB\). The code checks each assignment is a permutation. It recomputes the witnesses on replay, without storing the full matrices in the log.

| Dimension | Classes and targets | Verified assignments |
|---:|---:|---:|
| 4 | 14 | 196 |
| 5 | 27 | 729 |
| 6 | 60 | 3,600 |
| 7 | 117 | 13,689 |
| 8 | 246 | 60,516 |
| 9 | 490 | 240,100 |
| 10 | 1,002 | 1,004,004 |

[The run](binary_run.log) passed 1,956 targets and 1,322,834 assignments. The code uses one execution thread. These finite checks and the two Lean lemmas do not certify the full matrix and counting arguments above.
