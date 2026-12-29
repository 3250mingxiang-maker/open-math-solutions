# Kourovka 19.12 — Round 4, partial progress

**The universal conjecture remains open.** I found neither a counterexample satisfying simplicity nor a reduction to an established hard open problem. The statement in [original.lean](original.lean) is unchanged. The main new paper argument covers **every target of \(\mathrm{PSL}_n(q)\) for all sufficiently large \(n\), uniformly in \(q\)**. It gives no numerical starting dimension. Together with [the fixed-dimension argument](type_A.md) this leaves at most finitely many groups in this family, without identifying their full list.

## Round 4 results

| Range in \(\mathrm{PSL}_n(q)\) | Target classes covered for every normal subset | Evidence |
|---|---|---|
| All sufficiently large \(n\), all prime powers \(q\) | Every target, including split, nonreal and mixed classes | [Growth and matching proof](linear_growth.md), using the next row at bounded rank |
| \(n\ge100r^2,\ r\ge3\) | All lifts \(g\) of determinant one with \({\rm rank}(g-cI)=r\) for some nonzero ground-field scalar \(c\) | [Explicit transport proof](linear_transport.md) |
| \(n\ge4\), every \(q\) | Every cyclic lift, including every regular semisimple and regular unipotent lift | [Separate cyclic proof and finite cases](linear_cyclic.md) |
| \(4\le n\le10,\ q=2\) | Every target. Dimensions 6 through 10 extend the earlier finite coverage. | [Exact C++ verifier](binary_classes.cpp) and [run](binary_run.log) with 1,322,834 verified assignments |

The three infinite statements are paper arguments for review. Twelve new Lean lemmas check specific steps. The finite matrix computations verify the indicated instances or constructions only. Section 1.1 explains the changes in the proof, §5 gives commands and results, and §6 specifies the open cases.

## Results retained from Round 3

| Group | New range of targets, always for every normal subset | Detailed argument |
|---|---|---|
| \(A_n\) | **Every target for all sufficiently large \(n\)**, including split classes and fixed-point-free mixed types. No numerical starting degree is proved. | [Large alternating groups](large_alternating.md) |
| \(\mathrm{PSL}_n(q)\), \(n\ge4\) | Every target with a lift \(g\in\mathrm{SL}_n(q)\) satisfying \(\operatorname{rank}(g-cI)=2\) for some nonzero ground-field scalar \(c\), including the split double transvection at \(n=4\). Together with earlier results this covers ranks zero, one and two. | [Rank-two deviations](linear_rank_two.md) |
| \(\mathrm{PSL}_n(q)\) | Every unipotent lift \(D\) of rank \(r=\operatorname{rank}(D-I)\ge2\) if **\(n\ge16r-7\)**, or \(n\ge11r-5\) for even \(r\). The proof gives a sharper bound using the Jordan lengths. | [Unipotent multipliers](linear_unipotent.md) |
| \(\mathrm{PSL}_n(q)\) | Every semisimple lift \(D\) similar to \(D^{-1}\) with \(\operatorname{rank}(D-I)=2k>0\) if **\(n\ge15k-5\)**. With no nontrivial negative eigenvalue, \(n\ge11k-7\) suffices, or \(n\ge9k-5\) when all reciprocal pairs have ground-field trace. For negative pairs alone \(n\ge14k-4\) suffices. | [Semisimple multipliers](linear_semisimple.md) |

The three earlier linear results are uniform in the field. Both of the last two rows allow the rank to grow linearly with the dimension. The last row allows irreducible factors of unbounded degree. Section 1.2 explains those proofs.

## Results retained from Round 2

The two main advances are a simultaneous count of neighbors for groups of bounded Lie rank, and a bound on alternating-group support within a constant of half the degree. There are also exact results for particular multipliers in unbounded rank.

| Group or target | Extent of the Round 2 argument | Evidence |
|---|---|---|
| Finite simple groups of Lie type of absolute rank at most \(R\) | For each fixed \(R\), every target in all but finitely many such groups. The field threshold is not effective here. | [Bounded-rank proof](bounded_rank.md), [negative reflections](reflection.md), [symplectic transvections](transvection.md), [projection lemma](Projection.lean) |
| \(A_n\) | Every target of support \(m\) when \(n\ge2m+224\). Together with Round 1 this covers \(m\le\max(26,\lfloor n/3\rfloor,\lfloor(n-224)/2\rfloor)\). | [Proof](half.md), [local checks](check_half.py), [Lean identities](Enlargement.lean) |
| \(\mathrm{PSL}_n(q),\ n\ge3\) | Every target with a lift differing from a scalar by rank one, for every field. This includes transvections and semisimple homologies. | [Transvections](linear_transvection.md), [homologies](linear_homology.md), [invariant-factor checks](check_linear_tree.py) |
| Simple \(\mathrm{PSU}_n(q)\) and \(\mathrm{PSp}_{2r}(q)\) | Every projective transvection target, in all dimensions and fields. Dimension two uses the known \(\mathrm{PSL}_2\) result. | [Unitary proof](unitary_transvection.md), [symplectic proof](transvection.md), [fields 2 and 3](symplectic_small.md), including the finite \(\mathrm{Sp}_6(2)\) certificate |
| Nine explicit simple groups, including \(G_2(3)\) and \(\mathrm{PSU}_5(2)\) | All 257 target classes. Stored matching with two conjugators for each of the 7,893 rows. | [C++ enumeration](matrix_classes.cpp), [witnesses](matrix_witnesses.txt), [independent replay](replay_matrices.py), §2.2 |

## Results retained from Round 1

| Group or target | Extent of the result | Argument and evidence |
|---|---|---|
| Any finite group | Exact reduction to a symmetric class graph, including a test using only independent sets | [Reduction.lean](Reduction.lean) |
| Finite abelian groups | All targets | [Reduction.lean](Reduction.lean) |
| \(A_n\), \(5\le n\le37\) | Every target, including both halves of every split type | [explore.py](explore.py), [class_math.py](class_math.py), §3 below |
| \(A_n\), all \(n\ge5\) | Every single odd cycle and every involution, with arbitrarily many fixed points | [Alternating groups, §§1–4](alternating.md), [finite witnesses](tiles.json) |
| \(A_n\), all \(n\ge5\) | Every element of order three, with arbitrarily many 3-cycles and fixed points | [Order-three proof](threes.md), [finite witnesses](three_tiles.json) |
| \(A_n\), all \(n\ge5\) | Every target moving \(m\) letters with \(3m\le n\) | [One-third bound](third.md), using [local constructions](alternating.md) and [two auxiliary products](quarter.md) |
| \(A_n\), all \(n\ge5\) | Every target moving at most 26 letters | [bounded_support.py](bounded_support.py), [run summary](bounded26.json), §4 below |
| \(\mathrm{PSL}_3(q)\) for \(q\ge2\), \(\mathrm{PSU}_3(q)\) for \(q\ge3\) | Every target | [Linear and unitary groups, §1](type_A.md), [small-field enumeration](psl3.py) |
| \(\mathrm{PSL}_d(q),\mathrm{PSU}_d(q)\), fixed \(d\ge3\) | Every target for all sufficiently large \(q\) depending on \(d\) | [Linear and unitary groups, §2](type_A.md) |

The earlier alternating computations and support bounds remain useful in the finite range below the unknown starting point of the Round 3 theorem. For fixed Lie rank the previous argument also leaves finitely many groups at each rank without a general method to settle them.

For context, [Halasi, Maróti, Sidki and Bezerra, Theorem 1.3 and Lemma 3.1](https://zhalasi.web.elte.hu/papers/06.expansive.pdf) give the original matching equivalence and results including \(\mathrm{PSL}_2(q)\), the Suzuki groups and sporadic groups. [Ferudun's unrefereed manuscript](https://eulersolve.org/papers/owr-14299292-010/) reports \(A_5\) through \(A_{24}\), targets of support at most 6 and odd full cycles. The computations in this directory are independent of those certificates. I make no priority claim.

## 1. Exact interpretation and Lean reduction

I compared `original.lean` with `FormalConjectures/Kourovka/19_12.lean` in the supplied repository and checked the imported Mathlib definitions. A normal subset here need only be invariant under conjugation. It need not be a subgroup. Membership of \(x\) in a class carrier \(D\) is equivalent to \([x]=D\), and membership of \(z\) in the pointwise product means that \(z=xy\) for a member of each factor. For a finite group the two `Nat.card` expressions count entire conjugacy classes contained in the indicated sets. The product of conjugation-invariant sets is itself conjugation-invariant.

Fix a class \(C\). On the set of conjugacy classes put
\[
 X\sim_C Y \quad\Longleftrightarrow\quad
 \exists x\in X,\ y\in Y,\ xy\in C
 \quad\Longleftrightarrow\quad Y\subseteq X^{-1}C .
\]
This relation is symmetric because \(xy\) and \(yx\) are conjugate. Loops are allowed. Write \(\Gamma(S)\) for all neighbors of a set \(S\).

The original assertion for \(C\) is equivalent to the existence of a permutation \(\pi\) with \(X\sim_C\pi(X)\) for each \(X\). Such a permutation injects the classes in \(N\) into those in \(NC\) via \(D\mapsto\pi(D^{-1})\). Conversely apply the asserted inequality to the union of all \(X^{-1}\) for \(X\in S\). The classes in its product with \(C\) are exactly \(\Gamma(S)\). This is Hall's condition for the bipartite graph with two copies of the class set.

There is a useful further reduction. If \(|\Gamma(S)|<|S|\), set \(I=S\setminus\Gamma(S)\). Then \(I\) has no internal edges, even loops, and by symmetry \(\Gamma(I)\subseteq\Gamma(S)\setminus S\). Consequently
\[
        |\Gamma(I)|\le |\Gamma(S)|-|S\cap\Gamma(S)|<|I|.
\]
It therefore suffices to test independent sets. This also works in any induced subgraph after interchanging disjoint pairs of vertices.

[Reduction.lean](Reduction.lean) retains the exact original definition. `expansive_iff_matching` proves the permutation formulation, using injectivity on a finite set. `expansive_iff_independent` proves the second reduction. `expansive_commutative` takes \(x\mapsto x^{-1}c\) under the equivalence between elements and classes. Each of the three `#print axioms` checks returned exactly `[propext, Classical.choice, Quot.sound]`. These are partial theorems. The open assertion is not imported as a premise.

Round 2 adds two reductions to the same file. With an injection of exceptional sources \(B\) into classes \(P\) by valid edges, `expansive_of_reservations` needs only \(|\Gamma(J)\setminus P|\ge |J|\) for independent \(J\) disjoint from \(B\). In particular \(B\) itself can still be used on the output side outside \(P\). For the ordinary product arrows \(Y\subseteq XC\), `expansive_of_fractional` proves the desired inequality from nonnegative rational edge weights with row sums one and column sums at most one. It sums directly over the classes contained in the given normal subset. This is useful after passing through scalar quotients.

## 1.1 Round 4 arguments

### Strict growth of characteristic polynomials

For an invertible matrix of size \(n\) let \(f\) be the number of invariant factors of positive degree, \(s=n-f\) its support over the algebraic closure and \(m\) its minimal polynomial degree. At each \(m\) there are at most \(p(n)q^m\) full similarity labels by recording the degrees and the successive polynomial quotients. The main new estimate is that for fixed \(\eta,\kappa>0\), some \(\delta>0\) works for large \(n\) in
\[
  s(A),s(B)\ge\eta n,\quad m(A)\le(1-\kappa)n
  \quad\Longrightarrow\quad
  \#\{\operatorname{charpoly}(A zBz^{-1}):z\in{\rm GL}_n(q)\}
       \ge q^{m(A)+\delta n}.
\]
It also holds for \(A,B\) of determinant one with \(z\) restricted to the special group. This strict gain pays for the partition factor and projective identifications.

The [proof](linear_growth.md) takes subsequential limits of the mass in each fixed invariant-factor degree. If all mass on one side escapes to growing degrees, that matrix has \(f=o(n)\). It and a cyclic output have small centralizers. Character bounds give every cyclic output polynomial at the required determinant. If only a positive fraction escapes, cut equal-size direct sums out of both sides using packets of the short factors. One submatrix has arbitrarily small relative \(f\), and the other still has positive relative support. If no mass escapes, both sides have many copies of a fixed nonscalar block. After restriction of scalars a quadratic trace variation over an extension field gives exponentially many distinct ground-field polynomials.

In the large-support target case the character bounds first remove inputs with \(m\) too close to \(n\) by giving them loops. For inputs very close to a scalar and targets with many equal factors \(P\), insert the normalized input into the first coordinates of copies of a transpose companion. The substitution \(z=1-P(t)/P(0)\) recovers the original factors. The middle position of the unchanged run forces any scalar ambiguity to stabilize \(P\), and summing the differences around a finite scalar orbit removes that ambiguity. Reserve the small inputs with small \(m\) this way. A single remaining input of maximal \(m\) has enough fresh neighbors for all remaining members of the independent set. Targets with \(f=o(n)\) instead allow one large cyclic block or a selection of growing blocks.

### Arbitrary multipliers close to a scalar

When \(r=s(g)=o(n)\), write \(g=cD\) with \({\rm rank}(D-I)=r\). The earlier rank-one, rank-two and unipotent results apply in their respective cases. Otherwise \(D\) has at least two different irreducible primes. The [weighted determinant lists](linear_homology.md) allow the two directions to use \(D\) and \(D^{-1}\), respectively. The [cyclic product theorem of Bünger and Nielsen, restated as Theorem 1.3](https://arxiv.org/pdf/2606.17885#page=1), joins all opposite labels in nodes whose first degree is at least \(2r\).

* For **bounded \(r\)** the [explicit construction](linear_transport.md) takes \(r\) companions and one more factor \(A\). It prescribes the matrix of \(D\) on \({\rm im}(D-I)\) in upper Hessenberg form. Subdiagonal monomials and one link from \(A\) guarantee the desired rank and produce one cyclic top \(A Q\). Distinct cofactor degrees give \(q^{L-r}\) polynomials for first \(r\) degrees of sum \(L\). A single prime exclusion avoids earlier reservations. Counting the resulting loads and the high children together proves the quadratic dimension bound, including the separate small-field cases.
* For **\(r\to\infty,\ r=o(n)\)** apply the strict growth estimate to a prefix of total size between \(5r\) and \(7r\). Outside a small reservation there are at least \(q^{m+\delta r}\) choices of strictly higher minimal degree. An output of degree below \(9r\) has only \(q^{o(r)}\) possible changed prefixes, by counting partitions of elementary-divisor exponents. Thus the incident mass at any destination is exponentially small in \(r\), uniform even when \(n\) is much larger than \(r\). Process sources in ascending degree, then send only the residual imbalance in each high subtree to its parent. [Sections 5–6](linear_growth.md) justify these bounds.

### Cyclic targets at every field size

The [separate proof](linear_cyclic.md) uses the actual projective classes. The unsplit cyclic vertices make up at least half the graph in the range of the counting argument. Each unsplit nonprimary vertex is adjacent to all of them. Primary and split vertices need a second count using cyclic vertices with a simple rational eigenvalue. For a split input and a split target, simultaneous full conjugation alone does not specify both special classes. In a cyclic factorization one can vary the determinant on an invertible direct summand of a compressed matrix while fixing its kernel. The determinant of the row Krylov basis in the adapted coordinates stays fixed, so the target orientation is freely selectable. The exceptional split quadratic blocks use direct products with a companion. Three cardinality inequalities then imply the independent-set test. Explicit finite checks cover the small fields.

## 1.2 Round 3 arguments

### From half the support to all targets in sufficiently large alternating groups

The argument in [large_alternating.md](large_alternating.md) uses [Keller, Lifshitz, Marmor and Sheinfeld, Theorem 2](https://arxiv.org/pdf/2609.31453#page=2). Their preprint gives an absolute \(c>0\) such that for sufficiently large \(d\), the square of any class in \(A_d\) with at most \(cd\) cycles covers every nonidentity element. In particular every split input has a loop in our graph when \(n\) is sufficiently large. For nonsplit inputs simultaneous odd conjugation can select either target half, so counting different output cycle types is safe.

Write \(m,t\) for the support and number of nontrivial cycles of the target. Fix a sufficiently large constant \(K\). For an input of support \(s\), let \(L\) be its mass in cycles of length at least \(K\). If \(L\ge(1-\eta)m\) for sufficiently small fixed \(\eta>0\) and large \(m\), take those long cycles and as many further parts as needed to reach mass \(m\) and even sign. The cited square covering gives a loop on these letters, extended by inverse permutations on the rest. A packing argument handles \(n\ge10K^2m\) directly. We are left with \(m-L\) at least a fixed positive fraction of \(n\).

Reserve all inputs \(s\le t\) by grouping the decreasing list of target lengths into consecutive groups of sizes equal to input parts, padded by ones to total \(t\). One input cycle on marked points of the target joins each group. The decreasing sums recover the group sizes. Every reserved output has exactly \(n-m\) fixed points. For each remaining loopless input the new estimate is
\[
 \#\{\text{neighbor types with a different number of fixed points}\}
                    \ \ge\ (s+1)^{K+4}p(L),
\]
where \(p\) is the partition function. At specified \(s,L\) there are at most \((s+1)^K p(L)\) inputs. In any remaining independent set choose a vertex maximizing the displayed bound. Its neighbors alone suffice because the sum of \((s+1)^{-4}\) over \(s\ge1\) and \(0\le L\le s\) is less than one. This is the counting step formalized in [LargeAlternating.lean](LargeAlternating.lean).

The construction behind the estimate uses a fixed large number \(k=1000(K+1)\) of output cycles with variable lengths just above \(B=\lceil .56\sqrt{s}\log(s)/(\pi/\sqrt6)\rceil\). A separate product supplies a partition with parts below \(B\). The character estimate there uses the exponents \(1/5,1/5,1/2\) with a strict margin in the Frobenius sum. For plentiful short input cycles one can make the variable lengths without touching the long input parts. Otherwise one cuts intervals in the long input and the moved target and adds input fixed points. To retain the output lengths, use one-face products with two prescribed incidences and undo each internal cut in both factors simultaneously. Only the last cuts can affect the recorded output, costing at most nine unit changes to its cycle histogram. The partition asymptotic costs at most a factor of order \(s^{.40k}\), which is absorbed by the \(\gg B^{k-1}\) choices of lengths. The [full argument](large_alternating.md) treats the signs, the bounded supports, the fixed-point exclusions and the uniformity of these estimates.

### Prescribing the relative matrix in the linear groups

The obstacle to the previous tree method was controlling the similarity type of a rank-two change. Suppose \(x^{-1}y=I+w\varphi\), put \(u=xw,\ H=I+uf,\ \rho=1+f(u)\ne0\). Then
\[
 x^{-1}H^{-1}yH=(I+wg)(I+uf),\qquad g=(\varphi-fx)/\rho .
\]
The deviation maps into the plane spanned by \(w,u\). When \(w,u,xu\) are independent, three values of \(f\) control the two-dimensional restriction. The exact moving-space action and the rank determine the whole multiplier. In particular, transposing the old one-column moves preserves all the needed tree edges when the changed companion has degree at least three. [RankTwo.lean](RankTwo.lean) checks this identity, the inverse and the two columns of the restriction.

For a lift \(cD\) with \(\beta=\det D=c^{-n}\ne1\), the [rank-two proof](linear_rank_two.md) replaces the bottom of the tree. Two identical quadratic companions can be changed to one cyclic four-space by imposing traces on one diagonal block and choosing the off-diagonal coupling. We count capacities allowing the projective weights, including shared choices at \(n=4,\ \beta=-1\). For \(\beta=1\), reversible edges on the full linear orbits suffice except for a potentially split target of type \((2,2)\) at \(n=4\). There both special linear target classes are handled on actual classes by explicit matrices.

The remaining two proofs use the ordinary relation \(Y\subseteq XC\), symmetric for these real targets. Full linear conjugation preserves their projective target classes. Give each orbit of projective classes its cardinality as weight. It suffices to inject the orbits without a self-edge into adjacent orbits of at least equal weight. Apply the independent-set argument to formal copies of the orbits, then average one actual edge over full linear conjugation for each positive entry of the resulting transport.

* For a [unipotent target](linear_unipotent.md) of rank \(r\ge2\), every invertible matrix of minimal polynomial degree at least \(2r+1\) admits a special linearly conjugate matrix with the requested ratio. Six short integer matrices and a two-position extension construct the conjugator. For smaller minimal degrees, \(r+1\) identical elementary divisors of degree at least two can be combined into the unique elementary divisor of degree greater than \(2r\). This recovers the source even after scalar identification. Another assignment changes a large supply of identical singletons. A first estimate using Sylvester equations gives a quadratic dimension bound.
* **The linear improvement** comes from joining chains across separate cyclic summands. If the input supplies \(r\) independent triples of successive power-basis vectors in even rank, or quadruples in odd rank, a shear \(H=I+UF\) prescribes the desired Jordan chains on the image of \(x^{-1}H^{-1}xH-I\). In odd rank a single row dependence on the stack of \(F,Fx\) creates the extra position in one odd chain. Consequently the high-degree invariant factors of a loopless input occupy only \(O(r)\) dimensions. At most three elementary types occur among the smaller factors. If neither assignment above applies, their multiplicities imply \(n\le7r+2h-6\) for even \(r\), or \(n\le12r+2h-8\) for odd \(r\), with \(h\) the sum of the nontrivial block sizes. Since \(h\le2r\), this proves the stated bounds.
* For a [semisimple lift similar to its inverse](linear_semisimple.md), group the eigenvalues other than \(\pm1\) by their orbits under Frobenius and inversion. Each orbit comes from a two-dimensional determinant-one matrix over the field generated by \(\lambda+\lambda^{-1}\). Using the trace as a multiplication operator allows disjoint triples to realize the full reciprocal part, even for high-degree factors. Repeated two-spaces also work by restriction of scalars. On the remaining inputs mark a frequent elementary type. Negating whole copies realizes negative factors. On singletons the reciprocal part can be inserted, removed by its inverse, or realized without changing the label. Swapping the multiplicities zero and one of a prescribed multiset in the ambiguous case makes reversal unique for a given mark. Two different marks at a common output force a self-edge on a source.

## 2. Round 2 arguments and checks

### 2.1 Infinite families

**Counting neighbors at bounded Lie rank.** In [bounded_rank.md](bounded_rank.md), \(Q\) is the usual field size, or its square root for the Suzuki and Ree parametrizations. Write \(r\) for absolute rank. The decisive change from Round 1 is to count the image of many source classes together. A characteristic polynomial in the adjoint representation identifies a semisimple parameter up to bounded ambiguity. Conjugating the two factors inside rank-one subgroups gives translates of one-dimensional tori in the geometric image. They need not occur at the same translate for the different directions. Polynomial restriction and interpolation recover a lower bound on the **number of actual output classes**, even in twisted groups.

For a set of \(M\) sources admitting \(r\) independent directions, this yields
\[
                         |\Gamma(J)|\gg Q M^{1-1/r}.
\]
One transverse direction on a fixed character level gives \(\gg QM\). To see the first exponent, take a basis of standard monomials evaluated at the selected torus parameters. The exponents form a downward closed set of order comparable to \(M\). Some coordinate projection has order at least a constant times \(M^{1-1/r}\), as formalized in [Projection.lean](Projection.lean). In the geometric image, the omitted coordinate can range freely, giving a further factor of order \(Q\) at bounded degree times \(Q\). A fixed-point count by Bézout and a degree comparison transfer that estimate to the finite group. The [uniform character estimate of Larsen and Tiep, Theorem A](https://arxiv.org/pdf/2403.09046) makes independent sets \(o(Q^r)\), so this beats Hall's requirement for large \(Q\).

The proof uses [Guralnick, Malle and Tiep, Theorem 5.11](https://arxiv.org/pdf/1202.2627) to isolate the pairs with finite geometric semisimple image. It accounts for the rational classes in each exceptional case. In odd orthogonal groups the negative reflection requires [a separate argument](reflection.md) using the square class of a fixed line to keep a large supply of outputs disjoint from the reservations. Symplectic transvections require the separate arbitrary-rank argument below. The dependence of the estimates on rank prevents a uniform conclusion when the rank grows.

**Rank-one targets at arbitrary field size.** For [linear transvections](linear_transvection.md) one can construct loops by determinant-one shears and pair the remaining semisimple labels by cyclic blocks. The [unitary argument](unitary_transvection.md) uses the action of the determinant quotient on the special unitary classes over a full unitary class. [Symplectic transvections](transvection.md) permit replacing a cyclic block with another of the same degree and exponent by a rank-one update, using a norm over a quadratic algebra. Multiplicity vectors give a finite matching problem even after the projective sign quotient. [The two small fields](symplectic_small.md) use separate arrows for the unipotent pieces, and one finite group check.

For [semisimple projective homologies](linear_homology.md), the two determinants before scalar normalization differ. Arrange the full linear classes into a tree indexed by all invariant factors except the largest. A change in one column connects every pair of opposite labels at the same node. It also joins a child to selected vertices of its parent by combining two cyclic summands. After accounting for splitting and scalar stabilizers, the only local imbalances occur at leaves where the two largest invariant factors coincide. Irreducible polynomials of prescribed norm give sufficient distinct parent labels to send the excess up the tree. This yields a fractional matching of actual projective classes.

[check_linear_tree.py](check_linear_tree.py) verifies the finite partition bound in that argument and independently constructs the polynomial lists and capacities for all nontrivial permitted determinant ratios in the following ranges. These are tests of the construction, with no need to enumerate the elements of these large matrix groups.

| \(q\) | Dimensions tested, starting at 3 | Determinant ratios counted across the dimensions | Full labels counted on the two sides |
|---|---:|---:|---:|
| 3 | through 9 | 4 | 21,986 |
| 4 | through 7 | 6 | 23,416 |
| 5 | through 6 | 7 | 12,684 |
| 7 | through 5 | 8 | 29,664 |
| 9 | through 5 | 15 | 106,102 |
| 11 | through 4 | 13 | 14,176 |

In total the calculation checked 3,967 nodes, 208,028 label occurrences, 622 weights above one and 1,312 nonzero transfers of total mass 1,600. A dimension with no nontrivial ratio contributes zero.

**Alternating groups.** In [half.md](half.md) \(T\) counts the letters in source cycles of length at least three. For \(T\ge m\) and at least one fixed point or transposition, \(n\ge2m+2\) suffices for a type loop. Fixed points and transpositions enlarge two target cycles when their combined size overflows a source cycle. An internal arrow in one target cycle allows regrowth of that cycle by two letters at a time. These operations make it possible to handle \(T<m\). In the remaining exchange, a demand \(k\) can use only \(k-2\lfloor k/20\rfloor\) transpositions. If two different exchanges would collide, the overlap splits into increasing chains. Fixed-point enlargement absorbs the excess at each end of a chain, forcing a loop at one of the inputs. The constant 224 comes from summing the positive contributions \(8-4\lfloor k/20\rfloor\) over distinct integers \(k\ge2\).

[Enlargement.lean](Enlargement.lean) proves both local permutation identities and the integer estimate giving 224. [check_half.py](check_half.py) checks 3,273 even and 2,957 odd exact-cost groups through length 22, 1,855 groups with a padded letter and 2,468 short groups through 30 letters. In 3,000 additional seeded trials it verified 24,483 internal enlargement steps. It checks the two reduced merge constructions through demand 400. Modular symmetric-group character sums through degree 22 certified 41,476 instances overlapping the earlier mixed-resource criterion, 6,886 additional mixed instances and 2,141 instances without ones or twos. The independent checks use nonzero modular residues only. These small-degree calculations test local criteria and do not establish the infinite ranges by themselves.

### 2.2 New finite certificates

[The enumerator](matrix_classes.cpp) uses a single CPU thread and exact finite-field arithmetic. It forms three fixed products of elementary generators and enumerates their closure by breadth-first search, with full packed matrix comparison after hashing. Scalar normalization is applied in the projective groups. The generator checks include the defining forms, or the multiplication table on the trace-zero basis in the split octonion model of \(G_2(3)\). In that model the identity and trace-zero subspace are complementary in characteristic three. Preserving products on this basis and fixing the identity gives an automorphism. The reached orders agree with the order formulas of the respective groups. Breadth-first conjugation by the same generators partitions the whole group into classes and records conjugator paths.

For each target representative \(c\), actual products \(cx\) supply proposed edges. An augmenting-path search uses larger batches until it finds a permutation. Every selected row is checked with both \(cx\) and \(xc\), with class indices and explicit conjugators. The seed affects only generation and proposal order. A successful certificate is exact. Here are the [recorded results](matrix_run.log).

| Group | Order | Classes | Rows checked |
|---|---:|---:|---:|
| \(\mathrm{PSp}_4(3)\) | 25,920 | 20 | 400 |
| \(\mathrm{PSp}_4(4)\) | 979,200 | 27 | 729 |
| \(\mathrm{Sp}_6(2)\) | 1,451,520 | 30 | 900 |
| \(\mathrm{PSp}_4(5)\) | 4,680,000 | 34 | 1,156 |
| \(G_2(3)\) | 4,245,696 | 23 | 529 |
| \(\mathrm{PSL}_4(3)\) | 6,065,280 | 29 | 841 |
| \(\mathrm{PSL}_5(2)\) | 9,999,360 | 27 | 729 |
| \(\mathrm{PSU}_4(3)\) | 3,265,920 | 20 | 400 |
| \(\mathrm{PSU}_5(2)\) | 13,685,760 | 47 | 2,209 |

In [matrix_witnesses.txt](matrix_witnesses.txt) each group header gives the name, order and number of classes, followed by each class size and representative \(R_i\). For every target the rows are in output order \(j\). Each row contains an input index \(i\) and matrices \(x,g,h\). They satisfy \(xg=gR_i\) and \((xc)h=hR_j\) modulo the center. Each column is packed in base equal to the field order starting with the least significant digit. The extension fields use \(t^2+t+1\) over \(\mathbb F_2\) and \(t^2+1\) over \(\mathbb F_3\).

[The Python replay](replay_matrices.py) checks the matrix memberships, conjugation equalities and permutations independently for all 7,893 rows. It checks the listed sizes sum to the group order. Exhaustiveness and pairwise inequivalence of the classes rely on the C++ enumeration. The Python replay alone does not re-enumerate the groups.

A second compilation and complete enumeration reproduced the SHA-256 digests of both the witnesses and the log. The saved witness digest is `969a9fb595305c37c5693172e9a9278596820b9eb9fed78f3e554b46b8c6047d`.

### 2.3 Background from Round 1

The alternating-group arguments construct permutations of **types** and then lift them to actual classes, taking account of splitting. For a single odd cycle the low-rank types are paired by adding to their largest nontrivial part. One-face embeddings of bipartite multigraphs realize the prescribed products. The fixed-point-free involution and the unused half of a split target require separate arguments. For involution targets the construction uses a decomposition into small blocks, two exceptional exchanges and a four-letter extension operation. [involution_tiles.py](involution_tiles.py) verifies all 94 base products from stored permutations.

For order-three targets, [three_tiles.py](three_tiles.py) verifies 78 additional products. Here a split type can be interchanged with a nonsplit one at the level of types. The proof uses the two halves and one partner in a permutation of three vertices when the halves have a cross edge.

For sparse targets, a central device is the following. If the source contains \(m\) equal cycles of length \(d\), let the target move one marked letter on each of them. A target with nontrivial lengths \(\mu_i\) merges them into lengths \(d\mu_i\). These outputs have loops. The increasing-chain proof in [§5.1](alternating.md) shows that outputs from **loopless** sources do not collide even for different choices of \(d\). The work in [third.md](third.md) proves that enough repeated cycles are present whenever a loop cannot be constructed and \(n\ge3m\). It uses a local operation that enlarges two distinct target cycles by one each at the cost of a transposition in each factor.

In dimension three I use [Orevkov's class-product theorem](https://www.math.univ-toulouse.fr/~orevkov/u3q.pdf) to assign the low-rank classes partners with suitable eigenvalues and avoid the listed exceptional triples. The five small fields are checked by explicit matrices. In arbitrary fixed dimension the proof in [type_A.md](type_A.md) counts classes according to their number of distinct eigenvalues. A lower bound for the dimension of the characteristic-polynomial image of \(x^{-1}gcg^{-1}\) gives many distinct neighbors over finite fields by interpolation. When the dimension drops, a forced eigenvalue controls the number of sources sharing a partner. The remaining regular semisimple vertices have large degree, while the independent sets are small by [Larsen and Tiep's uniform character bound, Theorem A](https://arxiv.org/pdf/2403.09046). This is where the symmetric independent-set reduction is used.

## 3. Full alternating-group search through degree 37

### Class labels and the edge oracle

Cycle types are partitions of \(n\). Retain types with \(n-\ell(\lambda)\) even and split the types with distinct odd parts into two classes. The two halves are labeled by the parity of a conjugator from consecutive standard cycles in decreasing order. The centralizer of a split permutation is entirely even, so this is well-defined. Odd conjugation transports a full matching for one target half to a matching for the other. For the identity target use inversion.

For a fixed \(c\in C\) the number of factorizations \(c=xy\), with \(x\in X,y\in Y\), is
\[
 \frac{|X||Y|}{|A_n|} F_A(X,Y,C),\qquad
 F_A=\sum_{\theta\in\operatorname{Irr}(A_n)}
    \frac{\theta(X)\theta(Y)\overline{\theta(C)}}{\theta(1)}.
\]
The code evaluates \(2F_A\). Start with the corresponding symmetric-group sum \(F_S\) on the underlying types. Transpose partitions give equal summands, so one may keep one per pair with weight two, or weight one for a self-transpose partition. For every pair of positions \(i,j\) among \(X,Y,C\) with the same split type \(\tau\), add
\[
 e_\tau z_\tau s_i s_j\,
 \frac{\chi_{\lambda_\tau}(t_k)}{\chi_{\lambda_\tau}(1)}
 \begin{cases}e_\tau&\text{if one position is }C,\\1&\text{otherwise}.\end{cases}
\]
Here \(k\) is the remaining position, \(t_k\) its underlying type, \(s_i,s_j\in\{1,-1\}\) label halves, \(e_\tau=(-1)^{(n-\ell(\tau))/2}\), \(z_\tau=\prod_{a\in\tau}a\), and \(\lambda_\tau\) is the self-transpose partition with diagonal hooks \(\tau\).

Indeed, the split constituents have half the degree and values \((\chi\pm s\sqrt{e_\tau z_\tau})/2\) at that type, and \(\chi/2\) elsewhere. Adding their contributions cancels the odd powers of the square root. Complex conjugation on the third factor gives the additional \(e_\tau\). This is the standard alternating character formula in James and Kerber, *The Representation Theory of the Symmetric Group*, Theorem 2.5.13, also used by [Larsen and Tiep](https://arxiv.org/pdf/2305.04806).

Symmetric characters are computed by the Murnaghan–Nakayama rule. With \(n\) beads the beta numbers are \(\lambda_i+n-i\). Removing a rim hook of length \(k\) moves one bead down by \(k\) to a vacant nonnegative position. The sign is \((-1)\) to the number of beads crossed. Sparse recursion matrices implement these moves.

### Arithmetic and matching checks

For the large search all divisions are by character degrees, which divide \(n!\), and \(p=65537>n\) is prime. A nonzero residue proves an edge. **A zero residue never proves absence.** In the dense matrix multiplication the entries after reduction are integers in \([0,p-1]\). Every dot product is bounded by the row count times \((p-1)^2<2^{53}\), checked at runtime. Thus binary64 products and partial sums are exact integers. The integer products before modular reduction in the batched formula are at most \(2(p-1)^3\), within signed 64-bit range. The sparse character recurrence sums at most \(n\) signed residues per entry. The small exact mode uses \(n!\) times the rational sums and Python integers for the final accumulation.

A certified diagonal edge \(X\sim_C X\) permits a fixed vertex. For other vertices the script samples actual permutations \(y=x^{-1}gcg^{-1}\), with \(g\) even whenever required. If \(Y=[y]\) has a certified loop and is unused, the script can interchange \(X,Y\). Where greedy placement stalls it builds a graph of witnessed edges and uses augmenting paths. Every assignment must be a permutation. Randomness with a fixed seed only proposes products. Failure to find a matching in this subgraph would be inconclusive.

* Direct enumeration of all even permutations in degrees 4 through 8 checked every triple count against the exact formula. In \(A_4\), taking \(N=V_4\) gives two input classes but \(NC\) is one class for either half of the 3-cycles. This is a useful negative control. The normal Klein subgroup prevents simplicity.
* All targets passed for \(A_5,\ldots,A_{37}\). In degrees through 13 all chosen edges were also checked against the unreduced integer formula. The 33 scans contain 60,931 class labels in total, 371,916,982 assigned rows for the target representatives, and 373,465,077 rows after transporting the split targets. There were 17,936,145 trial products and 174 targets using the augmenting-path fallback.
* At degree 37 there were 10,871 classes, 10,836 representative targets and 117,798,156 rows checked before transport. Up to 1,036 vertices for one target lacked a certified diagonal edge. This count measures the search burden, not a Hall deficit.

The files [5–26](scan_05_26.json), [27–32](scan_27_32.json), [33–35](scan_33_35.json) and [36–37](scan_36_37.json) are run summaries. Individual permutations are regenerated and checked in memory. They are not archived as hundreds of millions of separate witnesses.

## 4. Support at most 26 in unbounded degree

The full scan handles \(n\le37\). In larger degrees these targets are nonsplit. Remove the identity, single odd cycles and involutions already handled. There are 1,205 remaining possible multisets \(\mu\) of nontrivial cycles of total mass \(m\le26\). The following finite computation uses the weaker cutoff \(n\ge5m\) from [alternating.md](alternating.md), so it does not depend on the later one-third improvement.

For each partition \(\lambda\) store a bit for each target not yet dealt with. Odd as well as even source types are retained during the recurrence. A symmetric-group loop on any submultiset extends to the whole type by adding mutually inverse cycles on the unused letters. A split source with a type loop is handled on both halves by odd conjugation. A bit can be cleared for any of the following reasons.

1. The largest part is at least \(m\), or the type contains \(\mu\) as a submultiset. These suffice by packing. Another sufficient test, with notation from §5 of alternating.md, is \(W+3t\ge2m\) and \(W>2(m-4(f+b+1))\). This excludes its only exceptional case.
2. In degrees at most 27 a nonzero modular symmetric-group character sum proves a loop. Here the two source types coincide, so the formula uses the squared character value even for an odd source.
3. The multiplicities satisfy \(f\ge m+2\), \(b\ge m\), or \(t\ge m+2\). These conditions permit a nonsplit merge for a genuinely loopless source, with \(d=1,2,3\) respectively. They persist under adding parts. If an eligible type already has a loop, we may keep it fixed unless used as a partner.
4. The degree is at least \(5m\), outside the range needed for that target.

Intersect the bit masks of all partitions obtained by removing one part. This is sound because a loop on a subpartition extends and both the merge eligibility and degree cutoff persist under enlargement. Above degree 27 one can generate all possible survivors just by prepending a largest part \(a<26\) to surviving partitions of weight \(n-a\). The program goes through degree 129, the last degree required for \(m=26\).

For each remaining even source in degree at least 38 the program finds a distinct nonsplit partner by explicit permutation products. It finds **two** different partners for a split source, since odd conjugation makes either edge available to either half. The checks forbid partners having the merge multiplicities or the unresolved bit. Thus the partner must have a proved loop, because neither it nor any subpartition could have been removed by the merge or degree cutoff. Both source and partner are checked to contain none of the three multisets \(d\mu\), \(d=1,2,3\), so they cannot be outputs of any of the universal merges. All reserved partners are distinct for that degree and target. They are disjoint from the remaining sources by their cleared bits.

Now interchange these pairs, perform the injective universal merges for the genuinely loopless eligible types, and use loops elsewhere. This proves the bounded-support result. [The recorded run](bounded26.json) had 2,359,763 residual even type–target pairs, producing 2,438,668 swaps after accounting for the split inputs, and zero unresolved entries. As with the full scans, the deterministic script recomputes the products.

## 5. Reproduction

### Round 4 verification

The following runs used the attempt directory for outputs, Python with assertions enabled, the supplied Lean repository for imports, one C++ execution thread and a two-thread limit for Lean and numerical pools. No GPU was used. Earlier group scans were retained. The binary verifier includes fresh checks of dimensions four and five.

| Verifier | Result and scope |
|---|---|
| [Transport bounds](check_transport_bounds.py) · [log](transport_bounds.log) | Exact rational checks for the partition products, high-child loads and merger bounds. The maxima over the binary lists for ranks 3 through 6 are \(5/8,53/128,129/512,569/4096\). For fields of order at least three the rank 3 and 4 bounds are \(1/6,1/18\), with a joint check by top degree for rank 3. |
| [Companion matrices](check_companions.py) · [log](companions_run.log) | Over fields of orders 2, 3, 4, 5, 7, 8, 9 and 11, the run checked 24,817 merged matrices, 876 prime exclusions, 154 complete parameter sets and 3,630 basis tests. It includes all 3,528 invertible upper Hessenberg actions of size three over fields 2 and 3. Also 1,400 substitution products, 12,524 decoded polynomials and 20,138 scalar invariance checks. |
| [Cyclic counts](check_cyclic.py) · [log](cyclic_run.log) | Uniform rational bounds for dimensions 4 through 255 with the stated field cutoffs, binary primary counts for 11 through 255, the large-dimension base estimate and exact invariant-factor enumeration for the 13 remaining small determinant slices of the counting proof. |
| [Cyclic orientations](check_cyclic_orientation.py) · [log](cyclic_orientation.log) | 2,240 factorizations including 1,043 split cyclic targets over fields of orders 3, 4, 5, 7, 8, 9 and 11. Every nonzero conjugator determinant occurred in each of 392 tests. The exceptional construction gave 24,024 products in 20 sets of choices over the odd fields. |
| [Binary projective groups](binary_classes.cpp) · [log](binary_run.log) | All 1,956 targets for \(4\le n\le10\) and \(q=2\). The search tried 5,295,640 products. The final permutations have 1,322,834 rows. The verifier made 3,943,442 prime-power kernel checks, including the checks on the starting representatives. The exact verification is described in [§4 of the cyclic note](linear_cyclic.md). |

[Ascending.lean](Ascending.lean) verifies nonnegativity, stabilization and capacity of the ascending rational flow and the residual imbalance identity. [Recovery.lean](Recovery.lean) proves cancellation on a finite orbit, the middle-position test, injectivity of polynomial substitution, recovery from distinct degrees, the jump between overlapping choices and the noncommutative shear expansion. [CyclicHall.lean](CyclicHall.lean) proves the independent-set count and numerical preservation under the swaps. All twelve `#print axioms` results in [the first log](round4_lean.log) and [the cyclic log](cyclic_lean.log) use only `propext`, `Classical.choice` and `Quot.sound`. These files do not import the open theorem.

```powershell
$w=(Get-Location).Path
$env:TEMP=$w
$env:TMP=$w
$env:PYTHONDONTWRITEBYTECODE='1'
$env:OMP_NUM_THREADS='2'
$env:OPENBLAS_NUM_THREADS='2'
$env:MKL_NUM_THREADS='2'
$env:NUMEXPR_NUM_THREADS='2'
$env:LEAN_NUM_THREADS='2'
$env:PATH="E:\tools\llvm\bin;$env:USERPROFILE\.elan\bin;$env:PATH"
python -u check_transport_bounds.py | Tee-Object -FilePath 'transport_bounds.log'
if ($LASTEXITCODE -ne 0) { throw 'bound verifier failed' }
python -u check_companions.py | Tee-Object -FilePath 'companions_run.log'
if ($LASTEXITCODE -ne 0) { throw 'companion verifier failed' }
python -u check_cyclic.py | Tee-Object -FilePath 'cyclic_run.log'
if ($LASTEXITCODE -ne 0) { throw 'cyclic verifier failed' }
python -u check_cyclic_orientation.py | Tee-Object -FilePath 'cyclic_orientation.log'
if ($LASTEXITCODE -ne 0) { throw 'orientation verifier failed' }
& 'E:\tools\llvm\bin\clang++.exe' -std=c++20 -O3 -fuse-ld=lld '-Wl,--threads=2' binary_classes.cpp -o binary_classes.exe
if ($LASTEXITCODE -ne 0) { throw 'compilation failed' }
.\binary_classes.exe | Tee-Object -FilePath 'binary_run.log'
if ($LASTEXITCODE -ne 0) { throw 'verification failed' }
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
& {
  lake env lean -j2 --root="$w" "$w\Ascending.lean"
  if ($LASTEXITCODE -ne 0) { throw 'Ascending failed' }
  lake env lean -j2 --root="$w" "$w\Recovery.lean"
  if ($LASTEXITCODE -ne 0) { throw 'Recovery failed' }
} | Tee-Object -FilePath "$w\round4_lean.log"
lake env lean -j2 --root="$w" "$w\CyclicHall.lean" | Tee-Object -FilePath "$w\cyclic_lean.log"
if ($LASTEXITCODE -ne 0) { throw 'CyclicHall failed' }
Set-Location -LiteralPath $w
```

### Round 3 verification

The commands below use PowerShell from the attempt directory, Python with assertions enabled and the supplied Lean repository. The scripts run on the CPU with exact arithmetic. They include exhaustive finite ranges and deterministic examples. They do not certify an asymptotic threshold or the full group-theoretic arguments. The older exhaustive group searches were retained without rerunning them.

| Verifier and log | What was checked in Round 3 |
|---|---|
| [Alternating](check_large_alt.py) · [log](large_alt_run.log) | 52,582 reservations, 17,910 one-face products covering all admissible pairs through degree 14, 720 incidence examples including 180 with at most four second-color vertices, 5,049 marked products, 64 assemblies with 354 simultaneous joins, 2,000 restoration tests and 175,280 partition conversions. |
| [Rank-two matrices](check_rank_two.py) · [log](rank_two_run.log) | Over fields of orders 2, 3, 4, 5, 7, 8, 9, 11, the checks include 2,888 changes from rank one or zero, 2,130 linear-tail edges, 19,998 trace menus and 8,037 cyclic extensions. |
| [Tree capacities](check_rank_two_tree.py) · [log](rank_two_tree_run.log) | 213 dimension and determinant slices with 5,808 active nodes at the bottom of the tree, 85,036 requests for nonscalar actions, 9,972 for scalar actions, and eight double uses of a top. Starting at dimension 4, the upper dimensions for fields 3, 4, 5, 7, 8, 9, 11, 13, 17 were respectively 15, 15, 15, 12, 10, 12, 9, 8, 5. |
| [Unipotents](check_unipotent.py) · [log](unipotent_run.log) | 18 integer ranks for the six starting matrices with 1,659 minors examined. The verifier checks a unit minor at the claimed rank and all minors one larger. Over fields 2, 3, 4, 5, 7, 9 it checked 1,644 full commutators for ranks 2 through 10, 504 companion mergers, and 360 lists with 1,144 Sylvester equations. |
| [Simultaneous windows](check_windows.py) · [log](windows_run.log) | 3,474 full ratios across all partitions of ranks 2 through 11 in the six unipotent test fields. The 1,476 even and 1,998 odd cases include identical companions, separate companions and consecutive windows of one longer companion. |
| [Semisimple pairs](check_semisimple.py) · [log](semisimple_run.log) | 3,091 simultaneous changes on disjoint triples and 120 on overlapping triples over the same eight fields as the rank-two tests, using overlap only in odd characteristic. A separate multiplicity test over symbols for field 7 checked 2,016 reversals and 15,619 cases with two admissible marks by searching for disjoint summands giving a self-edge. |
| [Trace fields](check_trace_fields.py) · [log](trace_fields_run.log) | 121 reciprocal and 79 mixed constructions using trace degrees 2 through 5 over the eight rank-two test fields. Also 52 repeated inputs and 20 scaled inputs with explicit conjugators after restriction from 4 or 8 to 2 and from 9 to 3. |

[The first Lean log](round3_lean.log) and [the window log](windows_lean.log) record the five imported reductions and sixteen new lemmas. All four commands exited 0. [LargeAlternating.lean](LargeAlternating.lean) checks `join_both`, `join_marked`, `joined_predecessor`, `telescope_rows`, `table_count` and `expansive_of_degree_table`. [RankTwo.lean](RankTwo.lean) checks `kick_inverse`, `rank_two_update`, `moving_columns`, `positive_image`, `layer_separation` and `fresh_summand`. [Windows.lean](Windows.lean) checks `shear_both`, `full_deviation`, `long_mass` and `dimension_bound`. Every `#print axioms` list is contained in `[propext, Classical.choice, Quot.sound]`. The degree-table theorem has explicit hypotheses about class counts, reservations and neighbors. The alternating and linear applications remain paper proofs.

```powershell
$work = (Get-Location).Path
$env:TEMP = $work
$env:TMP = $work
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:OMP_NUM_THREADS = '2'
$env:OPENBLAS_NUM_THREADS = '2'
$env:MKL_NUM_THREADS = '2'
$env:NUMEXPR_NUM_THREADS = '2'
$env:LEAN_NUM_THREADS = '2'
$env:PATH = "E:\tools\llvm\bin;$env:USERPROFILE\.elan\bin;$env:PATH"
python -u check_large_alt.py | Tee-Object -FilePath 'large_alt_run.log'
python -u check_rank_two.py | Tee-Object -FilePath 'rank_two_run.log'
python -u check_rank_two_tree.py | Tee-Object -FilePath 'rank_two_tree_run.log'
python -u check_unipotent.py | Tee-Object -FilePath 'unipotent_run.log'
python -u check_semisimple.py | Tee-Object -FilePath 'semisimple_run.log'
python -u check_windows.py | Tee-Object -FilePath 'windows_run.log'
python -u check_trace_fields.py | Tee-Object -FilePath 'trace_fields_run.log'
$w=(Get-Location).Path
$env:TEMP=$w
$env:TMP=$w
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
& {
  lake env lean -j2 -o "$w\Reduction.olean" --root="$w" "$w\Reduction.lean"
  if ($LASTEXITCODE -ne 0) { throw "Reduction failed" }
  $env:LEAN_PATH="$w;$env:LEAN_PATH"
  lake env lean -j2 --root="$w" "$w\LargeAlternating.lean"
  if ($LASTEXITCODE -ne 0) { throw "LargeAlternating failed" }
  lake env lean -j2 --root="$w" "$w\RankTwo.lean"
  if ($LASTEXITCODE -ne 0) { throw "RankTwo failed" }
} | Tee-Object -FilePath "$w\round3_lean.log"
lake env lean -j2 --root="$w" "$w\Windows.lean" | Tee-Object -FilePath "$w\windows_lean.log"
if ($LASTEXITCODE -ne 0) { throw "Windows failed" }
Set-Location -LiteralPath $work
```

### Round 2 reproduction

The Round 2 Python commands below replay the stored matrix witnesses and test the alternating and linear constructions. The C++ command regenerates the complete matrix enumeration and witnesses. It uses Clang and the LLD linker on this Windows host. It can be skipped for a quick replay. The three Lean files are checked from the read-only reference repository, with source files kept in this attempt directory.

```powershell
$work = (Get-Location).Path
$env:TEMP = $work
$env:TMP = $work
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:OMP_NUM_THREADS = '2'
$env:OPENBLAS_NUM_THREADS = '2'
$env:MKL_NUM_THREADS = '2'
$env:NUMEXPR_NUM_THREADS = '2'
$env:LEAN_NUM_THREADS = '2'
$env:PATH = "E:\tools\llvm\bin;$env:USERPROFILE\.elan\bin;$env:PATH"
& 'E:\tools\llvm\bin\clang++.exe' -std=c++20 -O3 -fuse-ld=lld '-Wl,--threads=2' matrix_classes.cpp -o matrix_classes.exe
.\matrix_classes.exe matrix_witnesses.txt | Tee-Object -FilePath 'matrix_run.log'
python -u replay_matrices.py
python -u check_linear_tree.py
python -u check_half.py
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
lake env lean -j2 "$work\Enlargement.lean"
lake env lean -j2 "$work\Reduction.lean"
lake env lean -j2 "$work\Projection.lean"
Set-Location -LiteralPath $work
```

All three Lean files exited successfully. The ten `#print axioms` results, five in Reduction, two in Projection and three in Enlargement, each listed only `[propext, Classical.choice, Quot.sound]`. The incomplete theorem in the original file was never used as a premise. The new Lean lemmas do not formalize the full infinite-family arguments.

### Round 1 reproduction

The following commands record the previous computations, with assertions enabled. Round 1 used Python 3.12.10, NumPy 2.4.6 and SciPy 1.17.1. The scripts limit numerical thread pools to two. The new computations also used CPU arithmetic. The Round 1 scans were retained as existing evidence and were not rerun in Round 2.

```powershell
$work = (Get-Location).Path
$env:TEMP = $work
$env:TMP = $work
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:OMP_NUM_THREADS = '2'
$env:OPENBLAS_NUM_THREADS = '2'
$env:MKL_NUM_THREADS = '2'
$env:NUMEXPR_NUM_THREADS = '2'
$env:LEAN_NUM_THREADS = '2'
python -u explore.py --brute --hi 26 --out scan_05_26.json
python -u explore.py --lo 27 --hi 32 --out scan_27_32.json
python -u explore.py --lo 33 --hi 35 --out scan_33_35.json
python -u explore.py --lo 36 --hi 37 --out scan_36_37.json
python involution_tiles.py
python three_tiles.py
python -u structural_check.py
python -u check_gluing.py
python -u bounded_support.py --support 26 --cutoff 27 --out bounded26.json
python -u psl3.py
python audit.py
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
lake env lean -j2 "$work\Reduction.lean"
```

For a quick check, `python audit.py` counts partitions by a separate recurrence in every scanned degree, validates the summaries and replays the brute-force tests and three small scans. A complete replay uses the full commands above.

The structural script checked 5,362 involution assignments, 10,612 single-cycle assignments, 7,256 order-three assignments and 9 sparse nonloop swaps through degree 20, plus the exceptional fixed-point-free partner types through degree 400. The local product script checked 941 even and 879 odd overflowing groups and 47,174 sufficient-condition instances. The matrix script checked all targets for the five small projective groups of orders 168, 5,616, 20,160, 6,048 and 62,400.

## 6. Remaining obstruction

**Status — partial progress.** The original universal statement is unproved. There is no counterexample or demonstrated hard barrier in these results.

* **Projective special linear groups.** The combination of uniform large dimension and fixed dimension with large field leaves finitely many possible exceptions, assuming the paper arguments. Neither threshold is effective here. Any remaining failure with \(n\ge4\) would need a noncyclic target outside the explicit small-rank and other ranges. For example the proof does not exhaust all noncyclic targets in dimension 11 over the binary field. The next concrete extension of the cyclic proof is to handle a target with invariant-factor degrees \(n-1,1\). One needs a factorization with that extra line and a count of which cyclic partners are lost for each input.
* **Other classical groups of growing rank.** The fixed-rank estimates do not give a threshold uniform in rank. A possible next step is to prove an analogue of (6) in [the growth proof](linear_growth.md) for unitary groups, counting allowed self-dual output polynomials. Character bounds apply when two centralizers are small, but the subspaces removed and the extension-field construction must respect the Hermitian form. In symplectic and orthogonal groups one must also track the form data that distinguish classes with the same elementary divisors.
* **Alternating and bounded-rank families.** There is no proved overlap between the explicit alternating scan through degree 37 and the asymptotic argument. An effective approach would replace the character-based second block and large-class square bound with cycle constructions with explicit constants. Fixed-rank Lie families also have remaining finite cases without general numerical cutoffs.
* **Verification boundary.** The complete infinite-family applications, prior bounded-rank arguments and cited external theorems still require mathematical review. The verified Lean lemmas and finite checks have only the stated scopes.
