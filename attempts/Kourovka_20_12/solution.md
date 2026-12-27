# Kourovka 20.12 — partial results on unique products

The target, with exactly the group and arity quantifiers of the original file, is
\[
   \forall\, G\ \text{a group},\quad
   \forall\, n\in\mathbb N,\quad 2\le n\ \Longrightarrow\quad
      \bigl(U_n(G)\ \Longleftrightarrow\ U_2(G)\bigr).
\]

**Round 2 status — PARTIAL_PROGRESS.** The implication \(U_n\Rightarrow U_2\) is proved for every \(n\ge2\). The converse for unrestricted groups remains open here. I have neither a proof of that implication nor a counterexample.

**New results in Sections 9–14.** For each prescribed row of \(AB\) in a bad triple, a simultaneous argument for noncommuting shifts finds a unique pair at \(AB,C\) whose first entry has no lift in that row. In particular, \(|A|=3,\ |B|\le3\) guarantees a unique triple product in a UP group for **every** finite nonempty \(C\). Lean checks these assertions and the implication from \(U_3\) to strong UP. For \((3,4,r)\), a separate argument reduces the adjacent grid to five trees and forces expansion by \(4/3\) using \(A\) alone. Two SAT engines exclude all 513 normalized cases for the three outstanding size-11 patterns and all 94 tree cases for \((3,4,5)\). Together with the earlier bounds this gives **total size at least 12** for any bad triple. A first failure at arity \(n\ge4\) would need total size at least \(2n+6\). The \((4,3,5)\) search leaves two of 86 cases open. Section 14 gives further restrictions on both. The finite computations and the paper deductions are distinguished from the Lean proofs below.

Sections 1–8 retain Round 1's results, including the equivalence under the left Følner condition and the weakly diffuse case. The size-17 example in Section 6 shows why checking just the four adjacent and grouped binary products is insufficient.

The question is G. M. Bergman's [Problem 20.12 in the Kourovka Notebook, version 52](https://arxiv.org/pdf/1401.0300v52#page=161). I use \(U_n(G)\) for the exact `HasUniqueNProd n G` of the supplied source, and **UP** for \(U_2(G)\). All factors are finite nonempty sets. A product is unique if exactly one **ordered tuple** gives that group element. Set multiplication discards multiplicities. A *bad* tuple of sets has no unique product.

[partial.lean](partial.lean) copies the definition with `Fin n`, `Finset G` and `(List.ofFn a).prod`. It uses the original `public import FormalConjecturesUtil`. I have kept the open statement out of the proof file. The theorem names below identify exactly which results are machine checked. The later deductions and SAT bounds are separate.

## 1. Reductions and a finite counting obstruction

The Lean theorem `two_iff` identifies \(U_2\) with Mathlib's `UniqueProds`. Prepending the singleton \(\{1\}\) gives a bijection on representing tuples at each output. Iterating proves \(U_n\Rightarrow U_m\) for every \(m\le n\) (`down`). UP implies torsion-freeness, since a nontrivial finite cyclic subgroup multiplied by itself has no unique product. In particular, finite groups cannot separate the two properties.

### The packing inequality

Let \(A_1,\dots,A_n\) be bad, write \(P_i=A_1\cdots A_i\), and put \(D=P_n\). For a finite \(T\subseteq G\), suppose that \(D^{-1},U\) have a unique product for every nonempty \(U\subseteq T\). Then
\[
          n|T|\ \le\ \sum_{i=1}^{n-1}|P_i^{-1}T|.                 \tag{1}
\]
This hypothesis holds for every \(T\) in a UP group. Only the one binary left factor \(D^{-1}\) is needed.

**Proof.** With \(U\) the current nonempty subset, take a unique pair \((d^{-1},g)\) for \(D^{-1},U\). For each tuple giving \(d\) and each proper cut \(i\), write \(d=ps\) at that cut. Record \((i,p^{-1}g)\). This point disappears when \(g\) is removed from \(U\). Indeed, if \(p^{-1}g=(p')^{-1}g'\) for \(p'\in P_i\) and \(g'\in U\), concatenate a prefix for \(p'\) with the suffix for \(s\). This gives \(p's\in D\) and
\[
            (p's)^{-1}g'=s^{-1}p^{-1}g=d^{-1}g.
\]
Binary uniqueness forces \(g'=g\).

One tuple gives \(n-1\) different points because the cut is recorded. A second tuple giving \(d\) gives another point. Otherwise every proper prefix agrees, and the common total and successive cancellation recover the same tuple. Deleting \(g\) therefore removes at least \(n\) points from the disjoint union of the layers \(P_i^{-1}U\). Iterating proves (1). The Lean proofs are `split_collision`, `splice_prod`, `private_slot`, `many_private_slots`, `packing`, `slots_card` and `expansion`.

The contrapositive is constructive for a finite input with decidable equality. If (1) fails, delete the right member of any unique pair in \(D^{-1},U\), starting with \(U=T\). This process must stop with a **nonempty** \(U\) and a binary failure.

### Consequence for amenable groups

The condition `LeftFoelner G` used in Lean says that for each finite \(K\subseteq G\) and natural number \(r\), some finite nonempty \(T\) satisfies
\[
                 r|KT| < (r+1)|T|.
\]
This is the finite-set version of the left Følner condition for discrete groups. Indeed, making each \(|kT\setminus T|\) smaller than \(\epsilon |T|\) gives \(|KT|\le (1+|K|\epsilon)|T|\) by a union bound. Conversely include \(1\) in \(K\) and use \(|kT\triangle T|=2|kT\setminus T|\). The case \(r=0\) is automatic.

Take \(K=\bigcup_{i<n,\,i\ge1}P_i^{-1}\) and \(r=n-1\). The right side of (1) is at most \((n-1)|KT|<n|T|\), a contradiction. Thus **\(U_n(G)\iff U_2(G)\) for all \(n\ge2\) under the left Følner condition**, as proved in `foelner_iff`. The identification with amenability uses the ordinary Følner criterion outside Lean.

There is a local restriction as well. Choose \(a_i^0\in A_i\), put \(p_0=1\), \(p_i=a_1^0\cdots a_i^0\), and replace \(A_i\) by \(p_{i-1}A_i p_i^{-1}\). All sets now contain \(1\), and products change only by a fixed right multiplier. The prefixes are nested, so (1) gives
\[
        |P_{n-1}^{-1}T|\ \ge\ \frac{n}{n-1}|T|.
\]
This holds in particular for finite \(T\) in the subgroup generated by the first \(n-1\) normalized sets. That subgroup is nonamenable. Reversing and inverting the tuple gives the analogous restriction at the other end.

### Weak diffusion

Call \(d\in D\) extreme if for each \(x\ne1\) at least one of \(xd,x^{-1}d\) is outside \(D\). If every nonempty finite set has such a point, all \(U_n\) hold (`diffuse_all`). In fact, distinct tuples giving \(d\) have a proper cut with distinct prefixes \(p,p'\). Exchanging their suffixes supplies both neighbors for \(x=p'p^{-1}\), contradicting extremality. This uses the extreme-point condition of [Bowditch, *A variation on the unique product property*, §1](https://bhbowditch.com/papers/bhb-product.pdf#page=3). The argument makes no assumption that UP implies that condition.

## 2. Extending the arity at an outer factor

Assume UP and \(U_{n-1}\), with \(n\ge3\). If the first factor lies in a left coset of an abelian subgroup, this tuple has a unique product. The last-factor version follows by reversing and inverting. In particular both outer factors of a failure at the least possible arity have size at least three, since any two-element set lies in a coset of a cyclic subgroup.

**Proof.** Translate the first factor on the left so that its elements commute pairwise, and call the resulting set \(S\). Write \(R=A_2\cdots A_n\) and let \(U\subseteq R\) be the set of products having a unique suffix tuple. If the full tuple is bad, no pair \((a,r)\in S\times U\) can be unique in \(S\times R\). Put
\[
                 F_k(g)=\{r\in R:g\in S^k r\}.
\]
I claim that \(\varnothing\ne F_k(g)\subseteq U\) implies \(|F_k(g)|\ge k+1\). The base case is immediate. If \(F=F_{k+1}(g)\) violated the claim, each nonempty child \(F_k(a^{-1}g)\), \(a\in S\), would equal \(F\). Indeed each is contained in \(F\) and has size at least \(k+1\) by induction. Let \(L\) be the nonempty set of indices of these children. Choose a unique pair \((a,r)\) in \(L\times F\) by UP. We have \(g=axr\) for an \(x\in S^k\). Any equality \(ar=bt\) with \(b\in S,t\in R\) gives
\[
                    g=xar=xbt=bxt.
\]
Thus \(b\in L,\ t\in F\), and uniqueness holds already in \(S\times R\), a contradiction.

On the other hand, apply \(U_{n-1}\) to \(S^k A_2,A_3,\ldots,A_n\). Its unique output \(g\) has \(\varnothing\ne F_k(g)\subseteq U\). For any \(r\) in that fiber, fix \(x\in S^k\) with \(g=xr\). Distinct suffix tuples for \(r\) stay distinct after multiplying their first coordinate by \(x\). Taking \(k=|R|\) now contradicts the claim. This is formalized in `reach_growth`, `pad_front`, `commuting_front_pair` and `abelian_coset_front`.

## 3. Matching criterion for the middle factor

For finite nonempty \(X,Y\) draw a bipartite edge \((x,y)\) exactly when \(xy\) is uniquely represented in \(XY\). Suppose

* these edges form a matching, meaning at most one edge at each vertex,
* the label \(xy\) of each edge belongs to \(B\), and
* \(B\subseteq XY\).

Then **\(A,B,C\) has a unique triple product in every UP group**, for arbitrary finite nonempty \(A,C\).

To prove this, choose a unique pair \((l,r)\) in \((AX)\times(YC)\). Let \(I\) be the set of \(x\in X\) occurring in \(l=ax\), and \(J\) the set of \(y\in Y\) occurring in \(r=yc\). Every element of \(I\times J\) must be an edge. If \(xy=uv\), then \((au,vc)\) is another pair representing \(lr\), forcing \(u=x,v=y\). The matching condition now forces both \(I\) and \(J\) to be singletons. Their product belongs to \(B\), so \(lr\in ABC\). Every other triple representation can be lifted by splitting its middle member in \(XY\). It must give the same \(l,r\), hence the same \(x,y\), and then the same \(a,c\) by cancellation. This proves `matched_middle`.

Two useful applications are formalized.

* **Commuting squares** (`commuting_squares`). If \(X\) is pairwise commuting and \(\{x^2:x\in X\}\subseteq B\subseteq X^2\), use \(Y=X\). The only possible unique pairs are diagonal.
* **Segments with gaps** (`power_segment_middle`). Suppose \(z\ne1,\ N\ge2\) and
  \[
             \{1,z^N\}\ \subseteq B\ \subseteq\{1,z,\ldots,z^N\}.
  \]
  Use \(X=\{1,z\}\), \(Y=\{1,z,\ldots,z^{N-1}\}\). Every interior exponent has two splittings. Only the opposite corners \((1,1),(z,z^{N-1})\) can be unique. In particular, after absorbing a translate into an adjacent factor, a two-element middle set in a bad triple must have ratio **not a proper power**.

For any arity \(n\ge3\), the same paper argument works for an interior factor under \(U_{n-1}\). Replace the consecutive factors \(A,B,C\) by \(AX,YC\) in the shorter input, keeping all other factors. A unique shorter tuple fixes all untouched coordinates and both grouped coordinates. The matching argument then recovers the original tuple.

## 4. Prescribing two missing neighbors

The Lean theorem `directional_unique` says that in a UP group, for any \(s,t\ne1\), some unique pair \((p,q)\) of \(P,Q\) has product \(d\) satisfying
\[
  \{sd,s^{-1}d\}\nsubseteq PQ,\qquad
  \{dt,dt^{-1}\}\nsubseteq PQ.                                   \tag{2}
\]
Both conditions hold at the **same** unique product.

Take \(X=\{1,s,\ldots,s^{|P|}\}\), \(Y=\{1,t,\ldots,t^{|Q|}\}\) and a unique pair \((l,r)\) for \(XP,QY^{-1}\). The index sets
\[
     I=\{i:s^{-i}l\in P\},\qquad J=\{j:r t^j\in Q\}
\]
within these intervals are nonempty and proper by torsion-freeness and the cardinality bounds. Choose \(i\in I,j\in J\) adjacent to vacant indices \(i+\epsilon,j+\delta\), respectively, with signs in \(\{-1,1\}\). Put \(p=s^{-i}l,\ q=r t^j\). A second representation of \(pq\) would lift to a second one of \(lr\) using the same indices. If \(s^{-\epsilon}pq\in PQ\), lift a representation using \(i+\epsilon,j\). The left coordinate must equal \(l\), contrary to the vacancy. A representation of \(pqt^\delta\) similarly contradicts the vacancy at \(j+\delta\). Lean uses `shift_exit` and `interval_boundary` for the finite interval argument.

For a tuple of arity \(m\ge2\) with \(U_m\), the proof works with \(X\) prepended to the first set, \(Y^{-1}\) appended to the last set and all other coordinates held fixed at the chosen unique tuple. This extension and the deductions below are paper arguments.

### A two-element middle set forces large outer sets

Normalize a putative bad triple to \(A,\{1,t\},C\), \(t\ne1\). Partition \(A\) into maximal runs along right multiplication by \(t\). Use left multiplication by \(t\) for runs of \(C\). A run of length one is called isolated.

Let \(P=A\{1,t\}\) and take a unique pair \((p,c)\) in \(P,C\). Badness of the triple forces two lifts of \(p\), so \(p,pt^{-1}\in A\) and \(pt^{\pm1}\in P\). In particular \(p\) belongs to a nonsingleton run of \(A\). Also \(t^{\pm1}c\notin C\), since otherwise a compensating change of \(p\) contradicts uniqueness. At \(d=pc\) both left neighbors for \(s=ptp^{-1}\) and both right neighbors for \(u=c^{-1}tc\) lie in \(PC\).

The value of \(s\) is constant throughout the run. By (2) one can exclude any fixed such run and any fixed isolated \(c\) simultaneously. Starting with one unique pair and then applying (2) yields at least two nonsingleton runs of \(A\) and two isolated members of \(C\). Reverse and invert to obtain both requirements on each side. Consequently
\[
                    |A|\ge6,\qquad |C|\ge6.
\]
Thus the total size in this case is at least 14. This deduction holds without any finite search.

### Several commuting directions at once

There is a further paper extension of (2). Take finite lists of nonidentity directions \(s_1,\ldots,s_u\) on the left and \(t_1,\ldots,t_v\) on the right. Require pairwise commutation within each list. One unique product can be chosen to miss a neighbor for **every** listed direction. Here is a finite argument that also handles relations among the directions.

Let \(D=PQ\). The commuting actions give an action of \(\mathbb Z^{u+v}\) by \(d\mapsto x d y^{-1}\), where \(x\) and \(y\) are the indicated products of powers of the \(s_i\) and \(t_j\). Write \(F_r(g)\) for the set of \(d\in D\) which can be sent to \(g\) using an exponent vector in the box \([-r,r]^{u+v}\). For every \(r\) there is a nonempty such fiber consisting entirely of unique products. Indeed take \(g\) unique in the binary product of the padded sets \(X_r P,QY_r^{-1}\), where \(X_r,Y_r\) are the two images of the box. For any fixed padding, two lifts of \(d\) would remain distinct.

Let \(m_r\) be the minimum cardinality of such a nonempty all-unique fiber. This is nondecreasing. A subbox of radius \(r\) in the radius \(r+1\) box can be chosen through any one occupied exponent vector, and translating the subbox back to the origin just changes \(g\) by the inverse action of its center. Thus \(1\le m_r\le |D|\), so take \(r\) with \(m_r=m_{r+1}\) and a minimizing fiber \(F=F_{r+1}(g)\). Every nonempty restriction to a subbox of radius \(r\) gives all of \(F\).

Suppose \(d\in F\) has both neighbors in \(D\) along some axis. There is an occupied vector interior in that coordinate. If a vector for \(d\) is on the boundary, moving one step inward gives a vector for one of the two neighbors. Choose a radius-\(r\) subbox through that occupied vector, centered at zero in the specified coordinate. Its fiber equals \(F\), so \(d\) itself has a representation interior in that coordinate. Both neighbors therefore belong to \(F\).

Finally \(F\) lies in a single orbit, identified after choosing an origin with a quotient of \(\mathbb Z^{u+v}\) by a stabilizer. Each axis has infinite order there, since a nontrivial pure left or right translation in a torsion-free group has infinite order on every point. A real homomorphism of this finitely generated abelian quotient can be chosen nonzero on every axis by avoiding finitely many proper hyperplanes. A maximizer on \(F\) cannot have both neighbors in \(F\) along any axis. By the preceding paragraph it cannot have both in \(D\) either.

### A stronger restriction on the individual cosets for a two-element middle set

Write \(A\) in disjoint sets \(a_i t^{E_i}\) and \(C\) in disjoint sets \(t^{F_j}c_j\), grouping by the entire right action or left action of \(\langle t\rangle\), respectively. Choose representatives so that each exponent set starts at zero, with maxima \(m_i,n_j\). Fill gaps and use
\[
       P=\bigcup_i a_i t^{[0,m_i+1]},\qquad Q=\bigcup_j t^{[0,n_j]} c_j
\]
with integer intervals. Every original triple lifts to a pair in \(P,Q\) by grouping its first two coordinates.

A unique pair giving \(a_i t^k c_j\) cannot be at \(k=0\) or \(m_i+1+n_j\), since these endpoints are original products and the unique pair then has only one original lift. At an interior exponent there are at least two splittings if \(n_j\ge1\). Hence every unique pair has \(m_i\ge1,\ n_j=0\) and \(1\le k\le m_i\). Its product has both neighbors in \(PQ\) along the left direction \(a_i t a_i^{-1}\) and the right direction \(c_j^{-1}t c_j\).

It follows from the preceding extension of (2) that the conjugates on the nonsingleton \(A\)-cosets cannot all commute, and neither can those on the singleton \(C\)-cosets. Reversing and inverting gives the other two restrictions. Thus each outer set meets at least two entire cosets in singletons and at least two others in multiple points, with a noncommuting pair of conjugates in each class. This strengthens the run count above.

### Consequences at the first failing arity

Take the least failing arity in the group. No two adjacent factors can multiply injectively, since merging them and applying the shorter property would solve that input. This excludes singleton factors. Two consecutive factors of size two are also impossible. Orient by reversal and inversion so that there is a preceding factor. Write the three consecutive factors as \(A,B,C\), where \(|B|=|C|=2\). Uniqueness after merging \(A,B\) forces both choices of \(b\) at the merged coordinate. A collision in \(B,C\) uses both columns by cancellation. For the selected \(c\), use the lift with the colliding \(b\) and replace \(bc\) by its other representation. The changed \(c\) contradicts uniqueness in the shorter tuple.

If the second factor has size two, then the first has size at least six even at higher arity. Normalize the second to \(\{1,t\}\). Merging the first two sets as above and using the left-hand part of (2) for the shorter input gives two nonsingleton runs in the first set. Instead merge the second and third sets. The unique shorter tuple has both lifts of that merged coordinate, using \(1\) and \(t\). Its first entry \(a\) must be isolated. If \(at\) or \(at^{-1}\) belonged to the first set, switch the middle choice in the appropriate lift and compensate with this neighbor of \(a\), changing the first entry in the shorter tuple. Furthermore the product has both left neighbors for \(ata^{-1}\) by changing the middle choice alone in the two lifts. The left part of (2) therefore gives a second isolated first entry. The penultimate case follows by reversal.

For \(n=4\), either all sizes are at least three or an interior size two forces the adjacent outer size to be at least six. For \(n\ge5\), the crude bound \(3+3+2(n-2)\) suffices. Hence a first failure at arity at least four has total size at least 12.

## 5. Additional restrictions on a minimal triple

Normalize \(1\in A,B,C\) and minimize the total size of a bad triple. These are further paper reductions.

**Characters.** The subgroup generated by the normalized sets has finite abelianization. Indeed, a nonzero homomorphism to \(\mathbb R\) would be nonconstant on at least one set. Replace each set by its maximizers. Any tuple giving a maximum-height product must already use maximizers in every coordinate. Thus the smaller triple would still be bad. A finitely generated abelian group with no nonzero real character is finite. This argument also works at other arities.

**Intersection of outer subgroups.** Put \(H=\langle A\rangle,\ K=\langle C\rangle\). Products associated to different double cosets \(HbK\) cannot collide, so minimality and \(1\in B\) imply \(B\subseteq HK\). If \(H\cap K=1\), write each \(b=h_b k_b\) uniquely. In the group \(H\times K^{\mathrm{op}}\), multiply the sets
\[
              \{(a,c):a\in A,c\in C\},\qquad
              \{(h_b,k_b): b\in B\}.
\]
Their pair products are \((a h_b,k_b c)\), and equality is exactly equality of the corresponding triple products, by uniqueness of the \(HK\) decomposition. Subgroups inherit UP, inversion identifies \(K^{\mathrm{op}}\) with \(K\), and direct products preserve UP by first choosing a unique pair of first projections and then a unique pair in those two fibers. This is a contradiction.

More generally, real characters \(f\) on \(H\) and \(g\) on \(K\) agreeing on \(H\cap K\) give a well-defined height \(h k\mapsto f(h)+g(k)\) on \(HK\). The height of \(abc\) is \(f(a)\) plus the height of \(b\) plus \(g(c)\). The maximizer argument forces both characters to vanish. In particular a minimally bad triple needs a nontrivial outer intersection, and compatible real characters cannot separate its factors.

### Reduction to a group with no proper nontrivial UP quotient

Assume some UP group fails some \(U_n\). Choose the least failing arity over all such groups, then the least total size at that arity. Normalize all factors to contain \(1\) and pass to the subgroup \(G\) they generate. For any nontrivial homomorphism out of \(G\), the projected tuple is bad. Otherwise take a unique projected product and restrict each original set to the fiber of the corresponding projected entry. Every representation of a product of the restricted tuple must lie in those fibers. The restricted tuple is still bad, and at least one set shrank because the original sets contain \(1\) and generate \(G\). This contradicts minimality.

Consequently every nontrivial UP image preserves the cardinality of each factor, since any smaller projected tuple would contradict the global size minimum. We can further choose a quotient \(J\) which is UP and nontrivial but has **no proper nontrivial UP quotient**. To see this, order the normal subgroups with nontrivial UP quotient by inclusion. The union of a chain gives a nontrivial quotient by finite generation. If the quotient by the union failed UP, lift a finite binary failure and select one distinct collision partner for each cell. All the finitely many required equalities hold at a common stage of the chain. Distinct labels in the limiting quotient were already distinct at that stage, contradicting UP there. Zorn's lemma now gives the desired maximal kernel. The projected tuple in \(J\) still witnesses failure at the original arity. This is an abstract reduction and supplies no example of such a group.

## 6. A finite obstruction to grouping triples

The first computational search used the even-sum lattice
\[
 G_0=\{(x,y,z)\in\mathbb Z^3:x+y+z\equiv0\pmod 2\},\qquad
 v*w=v+D(v)w,\quad D(v)=\operatorname{diag}((-1)^y,(-1)^z,(-1)^x).
\]
Parity gives \(D(v*w)=D(v)D(w)\), proving associativity. The identity is zero and \(v^{-1}=-D(v)v\). For an all-even vector the map is a translation. With two odd entries the linear part fixes a coordinate in which the translation is odd, so the square is a nonzero translation. This proves torsion-freeness.

The 14-element pool \(S\) in [verify_obstruction.py](verify_obstruction.py) uses the Promislow set construction in [Craven and Pappas, section 12](https://web.mat.bham.ac.uk/D.A.Craven/docs/papers/unitconj1009.pdf#page=33). All coordinates are explicit in the script and the calculations use only integer arithmetic. [explore.py](explore.py) used a Boolean choice for each pool member in each of three factors, required sizes at least two, and required at least two unique outputs in each of the four binary grids below. It prohibited singleton triple outputs. A cardinality bound was tightened after each model.

CaDiCaL reported 14,386 variables and 55,447 clauses at initialization, models of total sizes 18 and 17, then UNSAT at size at most 16. This minimum is restricted to the given pool and search conditions. The zero-based indices of one size-17 witness in the displayed order of `S` in the verifier are
\[
       A=(3,7,11,13),\quad B=(0,1,2,6,7,8,9,12),\quad C=(0,1,2,6,7).
\]
There are 160 triples, 21 elements of \(AB\), 29 of \(BC\), and 51 elements of \(D=ABC\). The multiplicity histogram is

| Number of representations | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Number of outputs | 0 | 15 | 22 | 8 | 4 | 2 |

The independent standard-library verifier also establishes the two-unique-product condition on **every** nonempty subrectangle with at least two cells of each grid.

| Binary grid | Unique outputs in full grid | Subrectangles covered |
|---|---:|---:|
| \(A,B\) | 11 | 3,793 |
| \(B,C\) | 18 | 7,865 |
| \(AB,C\) | 10 | 65,011,576 |
| \(A,BC\) | 6 | 8,053,063,549 |

Here is why the large counts need no exhaustive loop over the longer side. A one-row or one-column rectangle is handled by cancellation. For each subset of at least two rows on the shorter side, allow one output label as an exception and iteratively delete any column containing another label that appears just once. Such a column cannot occur in a subrectangle having no singleton outside the exception. All exception choices leave the empty set. A hypothetical subrectangle with zero or one singleton would survive for at least one choice. The number covered is \((2^{|L|}-1)(2^{|R|}-1)-|L||R|\) for a grid \(L,R\).

**Why this fails as a counterexample.** The verifier checks that \(S,S\) has zero unique products. It also finds a binary failure using \(D^{-1}\) and 32 surviving points of the even-sum box \([-3,3]^3\). As a numerical check on (1), in the radius-13 box \(T\) there are 9,841 points and
\[
  |A^{-1}T|+|(AB)^{-1}T|=12{,}364+16{,}601=28{,}965
      <29{,}523=3|T|.
\]
Thus even hereditary binary uniqueness on all four natural grids misses the obstruction. A proof by simply choosing a unique pair at successive cuts cannot infer that the two choices occur at a common output.

## 7. Ambient-group-independent SAT exclusions

[small_triples.py](small_triples.py) searches for necessary collision patterns in **any** UP group. It makes no finite-order assumption on the group. The completed batch excludes bad triples of total size at most 10, and the extended batch excludes sizes \((3,3,5)\) and their reverse. These exclusions are computational. The trust boundary includes the translation to clauses, the group deductions in Python, and the SAT engines. No formal proof trace for these bounds is claimed.

### Why the cases cover the bound

Put \(l=|A|,\ m=|B|,\ r=|C|\). We can require \(3\le l\le r,\ m\ge2\) by the outer-factor result, reversal and singleton elimination. An injective adjacent product would allow merging, so both \(AB\) and \(BC\) have collisions. Regard pairs of distinct middle indices involved in each type of collision as two families of edges on \(B\). Pick one edge of each kind with maximum possible intersection \(h\). The possibilities are \(h=2\) if \(m=2\), \(h=2,1\) if \(m=3\), and \(h=2,1,0\) otherwise.

Name the first collision \(a_0 b_1=a_1 b_0\). Orient the second as \(b_i c_1=b_j c_0\), with \((i,j)=(0,1),(0,2),(2,3)\) respectively for \(h=2,1,0\). Translate by
\[
 A'=a_0^{-1}A,\quad B'=B b_0^{-1},\quad C'=b_0 C c_0^{-1} b_0^{-1}.
\]
The full outputs change by fixed multipliers on the left and right, and both adjacent equality patterns are preserved. Each index 0 is now the identity, \(a'_1=b'_1\) and \(c'_1=(b'_i)^{-1}b'_j\). The other entries are formal letters. Different letters in different factors may coincide. Within each factor distinctness is enforced. Both outer sets must contain a noncommuting pair by Section 2.

### Necessary conditions and soundness of refinement

* Every triple cell has an equal partner differing in at least two coordinates, by cancellation. No two edges of opposite kinds may intersect in more than \(h\) vertices.
* Each of the four binary grids has at least two distinct singleton outputs, by Strojnowski's theorem for UP groups. See [Gardam, Proposition 1.20](https://www.math.uni-bonn.de/people/gardam/notes/groig.pdf#page=8) or Mathlib's `UniqueProds.toTwoUniqueProds_of_group`. For a grouped grid, a class of triple cells gives a unique grouped pair exactly when the ungrouped coordinate is constant throughout that class. Markers must be first in their class, so two markers cannot count the same output twice.
* In the extra batch, (2) supplies a unique pair at the split \(AB,C\) missing a left neighbor for \(a'_1\). Its \(AB\) entry has at least two lifts. They cannot use only rows 0 and 1, since crossing those two rows supplies both neighbors. Relabel one participating row beyond them as 2. If another lift has row \(u\), the difference \(a'_u(a'_2)^{-1}\) cannot be \(a'_1\) or its inverse. Impose the reversed requirement at the other split using \((c'_2)^{-1}c'_u\). The two relabelings are independent and preserve the chosen anchors.
* A word variable means that the word is the identity. An equality \(u=v\) uses \(uv^{-1}\). Freely and cyclically reducing, rotating, inverting and extracting a repeated root preserve the truth value in a torsion-free group. The program imposes transitivity and bounded common-prefix consequences. Any two of \(pu=1,\ pv=1,\ uv^{-1}=1\) imply the third.
* For a candidate model, a true relation with a signed letter occurring just once up to inversion can be rotated to \(xw=1\). Substitute \(x=w^{-1}\) and the inverse rule, retaining the original positive premises. If an asserted negative word reduces to the empty word or to a derived positive word, add the resulting implication from the retained premises. Extra word-length and round limits merely omit implications. An unresolved assignment raises an error, never a positive exclusion.

A true bad triple would satisfy every clause by taking the actual truth values of all word identities and choosing the indicated markers. CaDiCaL solves incrementally. A fresh Glucose 4 solver rechecks the final propositional formula from scratch. The engines share the encoding, so their agreement checks the SAT result and leaves the mathematical encoding to be audited separately.

| \((l,m,r)\) | Values of \(h\) checked | Result in both engines |
|---|---|---|
| \((3,2,3),(3,2,4),(3,2,5),(4,2,4)\) | 2 | UNSAT |
| \((3,3,3),(3,3,4)\) | 2, 1 | UNSAT |
| \((3,4,3)\) | 2, 1, 0 | UNSAT |
| \((3,3,5)\) | 2, 1 | UNSAT |

The first three rows give 11 cases through total size 10. The last row adds two cases at size 11. For triples of total size 11, the two-element middle case is already excluded by Section 4. The remaining size patterns at that stage, up to reversal, were \((4,3,4),(3,4,4),(3,5,3)\). Section 12 closes all three cases.

One partial assignment at \((3,4,4),h=1\) survived a short word-length cutoff. [check_residual.py](check_residual.py) records its 15 nonempty positive base relators. It eliminates letters \(4,5,6,3\) and applies two rounds of common-prefix cancellation. The shortest relation lengths after these rounds are 7 and 1. Both remaining generators must be the identity, contradicting distinctness in \(B\). This rejects only that assignment. The initial searches at \((4,3,4),h=2\) and \((3,4,4),h=1\) did not establish exclusions and were stopped without counting them.

## 8. Round 1 reproduction and starting point for Round 2

Run in the dedicated attempt directory. The checked environment used Lean 4.36.0 and Python 3.12.10 with `python-sat` 1.9.dev27. The finite witness verifier itself uses only the standard library. The SAT jobs use sequential solvers. These are small symbolic word problems with irregular branching, so I used CPU solvers and no GPU allocation.

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\check.ps1 -Threads 1
python -B -u .\verify_obstruction.py
python -B -u .\explore.py
python -B -u .\small_triples.py
python -B -u .\small_triples.py --extra
python -B .\check_residual.py
```

The Lean wrapper runs `lake env lean -j1` on the absolute workspace path to `partial.lean` from the reference project. All 14 printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. See [the Lean log](lean-check.txt), [the finite verification](obstruction.log), [the pool search](explore.log), [the main SAT results](small-triples.log) and [the extra SAT results](extra-triples.log). The `lean_verified` field in `RESULT.json` is false for the requested full statement. The Python flag refers to the completed finite tests.

**Starting point.** The packing argument leaves open a nonamenable group with uniform finite-set expansion. The missing-neighbor proof for several directions uses commuting actions to translate small boxes. A blanket extension to all finite direction families would already imply weak diffusion by taking \(P\) to be any finite set, \(Q=\{1\}\), and directions from \(PP^{-1}\setminus\{1\}\). The distinction between UP and diffusion is discussed in [Kionke and Raimbault, section 2.2, Question 1](https://arxiv.org/pdf/1411.6449#page=6).

The suggested next test was to mark all unique grouped pairs and use their left and right directions. Section 12 combines this idea with the new row obstruction in Section 9. The proof of that obstruction uses forward containment, a condition that survives without commutativity.

## 9. Round 2. Avoiding a row of the first grouped product

The first step restricts **all possible first coordinates of unique pairs**. It works with noncommuting shifts. [round2.lean](round2.lean) imports the earlier file. Its theorems use the original `HasUniqueNProd` definition.

### 9.1 A lemma for arbitrary finite sets of left shifts

Let \(P,Q,S\) be finite nonempty subsets of a UP group with \(1\in S\). Write
\[
 F(P,Q)=\{p\in P:\text{some }q\in Q\text{ gives a unique pair }(p,q)\}.
\]
Suppose \(S F(P,Q)\subseteq P\). Then
\[
  \exists p\in F(P,Q),\qquad s^{-1}p\notin P
                       \quad\text{for all }s\in S\setminus\{1\}.       \tag{3}
\]
There is no commutativity hypothesis. The simultaneous **forward** containment for all eligible \(p\) is essential to this argument.

**Proof.** Put \(P_k=S^kP\). If \((l,q)\) is unique for \(P_{k+1},Q\) and \(l=xu\) with \(x\in S,\ u\in P_k\), then \((u,q)\) is unique for \(P_k,Q\). A competitor lifts by multiplication by \(x\). Induction gives
\[
                F(P_k,Q)\subseteq F(P,Q).
\]
Indeed, at the induction step \(u\in F(P,Q)\) implies \(l=xu\in P\) by the forward containment. The pair stays unique on restriction because \(P\subseteq P_{k+1}\). These are `drop_multiplier` and `stay_inside`.

For \(s\in S\setminus\{1\}\) we must have \(s^{-1}\notin S^k\) for every \(k\). Otherwise \(s,s^{-1}\in S^{k+1}\). By Section 4 choose a unique pair \((p,q)\) for \(P_{k+1},Q\) missing one of the two left neighbors along \(s\). We just proved \(p\in P\), so both \(sp\) and \(s^{-1}p\) are in \(P_{k+1}\). Keeping \(q\) supplies both neighbors, a contradiction.

Now suppose (3) fails. For a unique pair \((p,q)\) at depth \(k+1\), take a nonidentity \(s\in S\) with \(s^{-1}p\in P\). This is possible by the inclusion above. Then \((s^{-1}p,q)\) is unique at depth \(k\). The fibers
\[
 R_k(u)=\{v\in P:u\in S^k v\}
\]
satisfy \(R_k(s^{-1}p)\subsetneq R_{k+1}(p)\). Prepending \(s\) gives inclusion. The point \(p\) witnesses strictness since \(s^{-1}\notin S^k\). Starting at depth zero with a nonempty fiber, induction gives \(|R_k(p)|\ge k+1\) for every unique pair at depth \(k\). UP at depth \(|P|\) is impossible. This proves `escape_predecessors`. The proof also shows that the semigroup generated by \(S\setminus\{1\}\) contains no identity.

### 9.2 The common-row obstruction and a simultaneous right gap

Let \(A,B,C\) be a bad triple. Call \(p\in AB\) **active** if \((p,c)\) is unique for \(AB,C\) for some \(c\in C\). Every such \(p\) has at least two lifts in \(A\times B\). Its *row set* is
\[
                        I(p)=\{a\in A:p\in aB\}.
\]
Then
\[
                \bigcap_{p\in F(AB,C)} I(p)=\varnothing.              \tag{4}
\]
Indeed, if a row \(z\) belongs to the intersection, apply (3) with \(P=AB,\ Q=C,\ S=Az^{-1}\). For every active \(p=zb\) we have \(Sp=Ab\subseteq P\). But a second lift \(p=av\), \(a\ne z\), gives \(s=az^{-1}\ne1\) and \(s^{-1}p=zv\in P\). This contradicts (3). In particular, the existence of a common row for all multiply represented products of \(AB\) suffices for success, regardless of how many such products there are.

More precisely, **for every \(z\in A\) and every \(t\ne1\)** there is a unique pair \((p,c)\) at \(AB,C\) such that
\[
            p\notin zB,\qquad
            \{pct,pct^{-1}\}\nsubseteq ABC.                          \tag{5}
\]
Take \(Y=\{1,t,\ldots,t^{|C|}\}\). The triple \(A,B,CY^{-1}\) is still bad. Any unique representation in it would give a unique original one after fixing the padding in the last coordinate. Apply (4) to find a unique \((p,r)\) at \(AB,CY^{-1}\) with \(p\notin zB\). The set \(J=\{y\in Y:ry\in C\}\) is nonempty, of size at most \(|C|<|Y|\). Choose \(y\in J\) with \(yv\in Y\setminus J\) for \(v=t\) or \(t^{-1}\). Then \(c=ry\) works. Any other pair giving \(pc\) lifts with \(y^{-1}\). A pair giving \(pcv\) would lift with \((yv)^{-1}\), forcing its last coordinate to equal \(ryv\in C\), contrary to the choice of \(yv\). Lean proves `multiple_left`, `avoid_row`, `bad_right_pad` and `avoid_row_right`.

### 9.3 Three rows force at least four middle entries

Suppose \(|A|=3\). For every specified pair of rows, (4) supplies an active \(p\) using exactly those rows by avoiding the third. Thus each row has **at least two different cells** with a collision in \(AB\). The two labels are different since their row sets are different.

Choose a unique pair \((a,q)\) for \(A,BC\). Badness forces \(q=bc=de\) with \(b\ne d\). Each of \(ab,ad\) must be singly represented in \(AB\). For example, replacing \(ab\) by another pair and keeping \(c\) would change \(a\) and contradict uniqueness at \(A,BC\). Row \(a\) therefore has at least two colliding and at least two noncolliding cells, so \(|B|\ge4\).

This excludes **every** \((3,m,r)\) with \(m\le3\), independently of \(r\), and by reversal every \((r,m,3)\) with \(m\le3\). In Lean, `exact_pair`, `two_colliding_columns`, `two_columns` and `middle_four` give the argument. The conclusion of `three_three_any` is the original ordered-function conclusion with `Fin 3` and `List.ofFn` on the indicated inputs. Reversal here and below means reversing the factors and inverting each element.

### 9.4 Application at the first failing arity

This paragraph is a paper extension. Suppose \(n\ge3\) is the first failing arity of a UP group, with first two factors \(A,B\). Keep the remaining \(n-2\) factors separate. In (3) replace a unique pair \((p,q)\) by a unique shorter tuple \((p,c_3,\ldots,c_n)\). Existence at every padding depth follows from \(U_{n-1}\). Dropping a fixed left multiplier, restricting a first factor, and growing the same prefix fibers leave all the other entries fixed. The single-direction gap used in the proof follows by the interval argument of Section 4 at arity \(n-1\). In particular one pads the first factor by \(1,s,\ldots,s^{|P|}\), chooses a unique shorter tuple, then moves its first entry to an occupied endpoint next to a vacancy. A representation of the missing neighbor would lift at the vacant index. Thus (4) applies to the merge of \(A,B\) in this arity as well.

If \(|A|=3\), each row again has two colliding cells. Instead merge \(B,A_3\) and choose a unique shorter tuple. The merged entry has at least two lifts using distinct members of \(B\), since the original tuple was bad. Each gives a noncolliding cell in the selected row of \(AB\) by the same replacement argument. Hence \(|B|\ge4\).

For \(n\ge4\) the two outer pairs of factors are disjoint. Each has total size at least seven. Indeed their outer member has size at least three by Section 2. A neighbor of size two forces outer size at least six by Section 4. If both sizes are at least three, the pair \((3,3)\) has just been excluded. Since every other factor has size at least two, a first failure at arity \(n\ge4\) has total size **at least \(2n+6\)**, in particular at least 14.

## 10. Round 2. The remaining geometry with three rows and four middle entries

Suppose \(A,B,C\) is bad with \(|A|=3,\ |B|=4\). The following paper arguments apply to **arbitrary** nonempty finite \(C\).

**Exactly three double products.** We already have one active double for each pair of rows. Each row has at most two free cells, where free means singly represented in \(AB\). A row used in a unique pair at \(A,BC\) must have exactly two free cells, with middle entries \(b,d\), and every such unique pair in that row uses both. If this were the only row \(a\) used, all those outputs would have both left neighbors for the fixed direction \((ab)(ad)^{-1}\), by crossing the two lifts. Section 4 rules this out. At least two rows therefore have exactly two free cells. Another multiply represented output would consume a further cell in at least two rows, which is impossible. The only repeated labels are the three specified doubles.

**A graph on the middle set.** Join the two middle labels in each double. No two edges coincide. Indeed, at the common outer row \(a\) of two collisions the middle labels must be different. If the same unordered pair \(\{b,d\}\) occurred twice, the other two outer rows would be \(abd^{-1},adb^{-1}\). This is a cyclic coset, excluded by Section 2. A simple graph with three edges on four vertices is a tree or a triangle and an isolated point.

**Eliminating the triangle.** Match the vertices of the middle triangle to the three outer rows so that the edge on rows \(i,j\) uses middle labels \(b_i,b_j\). This is possible since every permutation of the three edges of a triangle is induced by a vertex permutation. Each edge is direct, \(a_i b_i=a_j b_j\), or crossed, \(a_i b_j=a_j b_i\). Two direct edges would share a cell and have the same output. Thus at most one edge is direct.

Number the rows so that 01 and 02 are crossed. Normalize \(a_0=b_0=1\) by left translation on \(A\) and a right translation on \(B\) compensated on \(C\). Then \(a_1=b_1=x\) and \(a_2=b_2=y\). If 12 is crossed then \(xy=yx\), contradicting Section 2. Otherwise \(x^2=y^2=t\). Write \(P=AB\), \(M=\{x,y,t\}\) for the three double labels, and \(U=P\setminus M\). Then \(1,xy,yx\in U\).

Pad on the left by \(A=\{1,x,y\}\). We have
\[
                     AP\setminus AU\subseteq\{t\}.
\]
Indeed \(x,y\) come from \(A\cdot 1\), and \(xy,yx\) already lie in \(U\). Also \(xt=y(yx)\) and \(yt=x(xy)\). These cover every product in \(AM\) except possibly \(t\). For a unique pair \((l,c)\) at \(AP,C\), every expression \(l=ap\) gives a unique pair \((p,c)\) at \(P,C\), so \(l\notin AU\). But \(t\) has both neighbors \(yx,xy\) in \(AP\) along the nontrivial direction \(yx^{-1}\). This contradicts the left gap lemma for \(AP,C\).

**Consequences of the tree.** Normalize \(1\in A,B,C\) and put \(H=\langle A\rangle\). Walking along a tree edge \(a_i b_s=a_j b_t\) gives \(b_t=a_j^{-1}a_i b_s\). Thus \(B\subseteq H\). Products from different right cosets \(Hc\) do not collide. Restricting \(C\) to the coset containing 1 leaves a bad triple in \(H\). In a size-minimal example \(C\subseteq H\) already. This reduces the search in this family to a **two-generator group**.

There is also a quantitative expansion bound using only the first set,
\[
                 |XA|\ \ge\ \tfrac43 |X|
                 \qquad\text{for every finite } X\subseteq G.         \tag{6}
\]
For nonempty \(X\), take a unique \((l,c)\) at \(XP,C\). Set
\[
  E=\{p\in P: l p^{-1}\in X\},\qquad T=\{l p^{-1}:p\in E\}.
\]
Every \(p\in E\) is active. The edges indexed by \(E\) in the middle tree touch at least \(|E|+1\) vertices. For each such \(b\) choose an incident \(p=ab\). Then \(l b^{-1}=(l p^{-1})a\in XA\). If \(l b^{-1}=x'a'\) with \(x'\in X,\ a'\in A\), then \(l=x'(a'b)\) implies \(x'\in T\). Deleting \(T\) therefore removes at least \(|E|+1\) distinct points from \(XA\). Since \(1\le |T|=|E|\le3\), iteration proves (6). More generally the same argument works whenever every nonempty family of active labels has at least \(\lambda\) times as many incident middle entries as labels. It gives \(|XA|\ge\lambda|X|\).

For reference, let \(b_{ij}\) denote the index of the middle entry at row \(i\) in the double shared by \(i,j\). The table lists the five possibilities for \((b_{01},b_{10},b_{02},b_{20},b_{12},b_{21})\) up to row and middle permutations. The entries in the last column are the free middle pairs by row.

| Six indices | Free middle pairs |
|---|---|
| 0 1 1 2 0 3 | 23, 23, 01 |
| 0 1 1 2 2 3 | 23, 03, 01 |
| 0 1 1 2 3 0 | 23, 02, 13 |
| 0 1 1 2 3 1 | 23, 02, 03 |
| 0 1 2 1 2 3 | 13, 03, 02 |

[tree_search.py](tree_search.py) checks the \(4^6\) tables by taking orbits under \(S_3\times S_4\). It requires all four entries to occur, distinct labels on each edge, distinct cells at each row, and three different unordered edges. See [the orbit log](tree-orbits.log). It reconstructs \(B\) from two free generators and checks the prescribed equalities and multiplicities by free reduction. Additional relations in the ambient group can only identify more outputs. The argument above excludes any additional identifications in \(AB\).

## 11. Round 2. A consequence of arity three

Klyachko's strong unique product property requires two unique pairs with different second coordinates whenever that factor has at least two elements. He gives an implication from arity four in [*How to generalize known results on equations over groups*, discussion of strong UP](https://arxiv.org/pdf/math/0406382#page=3). Here the two central factors can be merged. **\(U_3\) implies strong UP.** This is a necessary consequence of a positive solution to the original problem.

Take nonempty finite \(X,Y\), with \(|Y|\ge2\). A unique tuple in
\[
                      X,\quad YY^{-1},\quad X^{-1}
\]
has the form \((x,d,z^{-1})\). For **every** splitting \(d=yv^{-1}\), both \((x,y)\) and \((z,v)\) are unique in \(X,Y\). For example \(ab=xy\) gives the triple \((a,bv^{-1},z^{-1})\) with the same product, forcing \(a=x\) and then \(b=y\). The other end follows by using \((x,yb^{-1},a^{-1})\) if \(ab=zv\). If \(d\ne1\), the two second entries differ already. If \(d=1\), use two different diagonal splittings and take one endpoint pair from each. Different pairs that are both unique have different products. Lean verifies `triple_of_three`, `mirror_pairs` and `three_implies_strong`. This deduction does not establish strong UP from binary UP alone.

## 12. Round 2. Completing total size 11

The three outstanding size patterns from Section 7 are now excluded. The argument uses (5) and a different normalization from Round 1. It has no finite ambient group assumption.

### Selecting two active collisions on each side

At \(AB,C\) take an active \(p\) with smallest row set \(E\), and any two distinct rows \(a_i,a_j\in E\). Crossing the lifts supplies both left neighbors of \(pc\) for \(s=a_j a_i^{-1}\), for every \(c\in C\). By (2) some unique grouped pair has first coordinate \(p'\) whose row set \(F\) cannot contain any pair with this same direction up to inversion. In particular \(E\not\subseteq F\), and \(F\not\subseteq E\) by minimality. Both sets have size at least two.

If the outer set has size at most four, choose the following two marked edges. When \(F\) contains one of \(i,j\), use \(\{i,j\}\) and join their common row to a member of \(F\setminus E\) for the second edge. Otherwise \(F\) avoids both. Then \(|E|\le|F|\le2\), and the two edges are disjoint. In either case their directions differ up to inversion. Each edge's unshared vertices are absent from the **entire** row set of the other active label. For larger outer sets one may drop the distinct-directions condition and take a common vertex with one exclusive vertex on each side if there is an intersection, or arbitrary pairs from disjoint supports. Repeat independently on \(C^{-1},B^{-1},A^{-1}\).

Normalize \(a_0=b_0=c_0=1\) as in Section 7. A marked equation \(a_i b_j=a_k b_l\) determines \(a_k=a_i b_j b_l^{-1}\). Thus two edges sharing their first row determine two other rows from \(B\) alone. Two disjoint edges each determine one row from their starting row. The formula on the other side uses \(C^{-1},B^{-1}\). Different formal generators may have equal values across different factors. The normalization eliminates **four** outer entries in addition to the three identities.

In [avoid_search.py](avoid_search.py), `anchors` enumerates two directed pairs of middle indices for a shared vertex, or two unordered pairs with repetition for disjoint edges. The latter edges can be oriented independently by swapping their row names. At a shared vertex identical directed pairs would name the same other row by cancellation. We quotient by edge exchange, simultaneous relabeling of the middle indices, and reversal with inversion for equal outer sizes. Reversal swaps the two anchor descriptions because the second description already uses the inverse sets. The left representative is minimized first, and the right one under its stabilizer. A separate orbit and log check is described below.

### What is actually tested

* Word variables, free and cyclic reduction, torsion-free root extraction and equality transitivity have the meaning given in Section 7. Every cell whose formal output occurs once must have an equal partner. Every other formal output already has two lifts. Factor elements are pairwise distinct within each set. Each normalized outer set has a noncommuting pair by Section 2.
* A marked \(AB\) label must be active at some \(c\). This requires exactly the absence of a cell of equal output with a different last entry. With the total product fixed, the last entry determines the grouped first entry. The symmetric test uses the first entry. Opposite exclusive rows are forbidden as additional lifts. The computer may stop a case as soon as even a subset of the necessary conditions is unsatisfiable.
* For a surviving equality \(a_i b_j=a_k b_l=p\) at \(c\), the product \(pc\) has both neighbors for each of the axes
  \[
     s=a_k a_i^{-1},\qquad t=c^{-1} b_j^{-1} b_l c.
  \]
  The crossed triples are the two neighbors, with a possible interchange of signs. Axes are compared up to inversion. For every prescribed left axis, at least two different right axes must occur among marked edges with a different left axis. Otherwise (2) would exclude every possible grouped unique pair. Likewise, for every prescribed row \(z\), at least two different right axes must occur among marked edges whose **whole label** avoids \(zB\), by (5). An empty list of candidates is impossible in either test. The code distinguishes axes by freely reduced words, so coincident values in the actual group can only *decrease* the number of different axes. Counting syntactically different axes as different gives a necessary condition. The reverse cut gets the same tests.
* For each relator \(p\) with a letter occurring once up to inversion, eliminate that letter under the hypothesis \(p=1\). If two other words \(u,v\) then have identical canonical images, impose \(p=1\Rightarrow(u=1\leftrightarrow v=1)\). The empty word is always true. The refinement loop also tries chains of these eliminations on asserted positive relators. A relator that becomes empty, or agrees with a known positive one, is implied by the original premises used. The slower fallback combines rotations by common-prefix cancellation and unions their premise sets. Length and iteration cutoffs merely restrict which consequences are derived. An unresolved assignment causes an error.
* [portable.py](portable.py) implements the word passes in Python. The optional [C++ helper](consequences.cpp) sends conditional implications to [word_oracle.py](word_oracle.py). [replay.py](replay.py) checks each such implication with Python tuple operations before it is added. The complete size-11 batch was also rerun without loading the helper.

A real bad triple would satisfy the clauses in at least one normalized case, with the actual truth assignment for the word variables. CaDiCaL 1.9.5 works incrementally. Glucose 4 rechecks the final clauses from scratch. Both returned UNSAT in every case below.

| Sizes | Normalized cases | Final clauses summed over cases | Refinements | Common-prefix fallbacks |
|---|---:|---:|---:|---:|
| \((4,3,4)\) | 50 | 316,090 | 1,021 | 27 |
| \((3,4,4)\) | 264 | 1,672,307 | 222 | 53 |
| \((3,5,3)\) | 199 | 1,435,452 | 283 | 87 |
| Total | 513 | 3,423,849 | 1,526 | 167 |

The Python and native runs agree case by case on the counts. They share the encoding, canonicalization convention, and fallback. The second SAT engine checks only the propositional result. The group argument requires the separate justification above. There is no claim of a Lean proof of the SAT translation or a replayed SAT proof trace.

Combining this table with Sections 4, 7 and 9, **a bad triple in a UP group has total size at least 12**. For a first failing arity greater than three the paper bound is \(2n+6\). These lower bounds leave arbitrarily large inputs open.

### Audit, reproduction and limitations

[audit_round2.py](audit_round2.py) independently forms the raw pairs of anchors before renaming middle entries or exchanging the outer sets. It applies all the permutations to each proposed representative and checks that the resulting orbits are disjoint and cover the raw sets. The raw counts are 441, 5,742 and 36,100 respectively. It also checks the small support-selection step, both anchored equations on each side, the logged index ranges and totals for both word passes, the original definition, and the 26 printed Lean axiom lists.

From the attempt directory the following reproduces the main Round 2 tests. The Lean check compiles `partial.lean` into the attempt directory and imports it from there. The default Python path needs `python-sat` and does not load the C++ library.

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\check-round2.ps1 -Threads 1 | Tee-Object -FilePath round2-lean-check.txt
$env:KOUROVKA_NATIVE='0'
python -B -u avoid_search.py 4 3 4 --log portable-434.log
python -B -u avoid_search.py 3 4 4 --log portable-344.log
python -B -u avoid_search.py 3 5 3 --log portable-353.log
python -B tree_search.py
```

For the optional native run on this machine, [compile.ps1](compile.ps1) uses the local Visual Studio Build Tools installation. All SAT calls are sequential within each search. At most three single-threaded jobs were run together. The searches involve short word substitutions and branching, so there was no GPU allocation.

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\compile.ps1
$env:KOUROVKA_NATIVE='1'
python -B -u avoid_search.py 4 3 4 --log avoid-434.log
python -B -u avoid_search.py 3 4 4 --log avoid-344.log
python -B -u avoid_search.py 3 5 3 --log avoid-353.log
python -B audit_round2.py
```

See [the Lean log](round2-lean-check.txt), [the audit](round2-audit.log), the portable logs [434](portable-434.log), [344](portable-344.log), [353](portable-353.log), and the native logs [434](avoid-434.log), [344](avoid-344.log), [353](avoid-353.log). The two sets of logs retain the separate timings. The example in Section 6 remains a failure of binary UP in its ambient group and cannot disprove the conjecture.

## 13. Round 2. Arbitrary right padding and the case of two outputs

There is a useful way to record more information than the single right direction in (5). Write \(D=ABC\), \(P=AB\), and for a specified \(z\in A\) let
\[
 E_z=\{pc:\ (p,c)\text{ is unique in }P,C,\ p\notin zB\}.
\]
For every nonempty finite \(Y\) in the group,
\[
              DY\setminus (D\setminus E_z)Y\ne\varnothing.          \tag{7}
\]
Indeed \(A,B,CY\) is bad. Apply (4) at this padded triple to get a unique pair \((p,r)\) with \(p\notin zB\). For \(g=pr=d y\) with \(d=u c\in PC\) and \(y\in Y\), uniqueness gives \(u=p,\ cy=r\). Any other representation of \(d\) in \(P,C\) could be multiplied on the right by \(y\) and would give the same \(p,c\) by cancellation. Thus **every** lift of \(g\) through \(D,Y\) has its first entry in \(E_z\). This is the statement of `avoid_row_pad`.

### A simultaneous condition for whole words

Here and in the rest of this section the deductions from (7) are paper arguments. Put \(E=E_z\) and
\[
              S=\bigcap_{d\in E}d^{-1}D,\qquad
              W=\bigcup_{k\ge0} S^k .
\]
There is a single \(d\in E\) such that
\[
                         d w^{-1}\notin D
             \qquad\text{for every }w\in W\setminus\{1\}.             \tag{8}
\]
No nonempty product of elements of \(S\setminus\{1\}\) can equal 1.

To see this, let \(R_k=D S^k\setminus(D\setminus E)S^k\). These sets are nonempty by (7). We have \(R_0=E\). If \(R_k\subseteq E\), every member of \(R_{k+1}\) belongs to \(R_k S\subseteq ES\subseteq D\), since a disallowed lift before the final multiplier would still be disallowed afterwards. As \(1\in S\), we obtain \(R_{k+1}\subseteq R_k\).

Suppose \(s\ne1\) is in \(S\) and \(s^{-1}\in S^k\). Use (5) for \(A,B,CS^{k+1}\) with right direction \(s\). Its output belongs to \(R_{k+1}\) by the proof of (7), and hence to \(D\). Both its \(s\)-neighbors then lie in \(DS^{k+1}\), a contradiction. This proves the assertion about products. The nonempty intersection \(R_\infty\) is finite. If \(d\in R_\infty\) and \(d w^{-1}\in D\) for \(w\in W\), then \(d w^{-1}\in R_\infty\), since any forbidden lift could be followed by \(w\). The relation \(d'\prec d\) defined by \(d=d'w\), \(w\in W\setminus\{1\}\), is transitive and irreflexive by the product assertion. A minimal member of \(R_\infty\) proves (8).

### A finite cycle test when exactly two outputs remain

Suppose \(E=\{d_0,d_1\}\) and a common left direction \(s\ne1\) satisfies
\[
                     \{s,s^{-1}\}E\subseteq D\setminus E .
\]
Put \(t=d_1d_0^{-1}\). Then **no word**
\[
         s^{\epsilon_m}t^{\delta_m}\cdots s^{\epsilon_1}t^{\delta_1},
           \qquad m\ge1,\qquad \epsilon_i,\delta_i\in\{-1,1\},        \tag{9}
\]
**equals the identity.** This applies in particular to any two-element \(E_z\) when \(|A|=3\). In this case both grouped pairs have the other two rows as lifts. Take \(s=a_j a_i^{-1}\) for those two rows. Indeed, if \(p=a_i b=a_j b'\) then \(sp=a_j b,\ s^{-1}p=a_i b'\), so both left neighbors are in \(D\). If a crossed neighbor is in \(E_z\) then \(d_1=s^{\pm1}d_0\). The conjugates \(d_0^{-1}s d_0\) and \(d_1^{-1}s d_1\) coincide. Both outputs therefore have both right neighbors along this common nontrivial direction, contradicting (5). The same argument with a single output excludes \(|E_z|=1\) for three rows. In fact (5) excludes a singleton for any number of rows, using any two lifts at that one output. With three rows the three sets \(E_z\) are disjoint because every active label uses at least two rows. There are consequently at least **six distinct unique outputs** of the grouped product \(AB,C\).

More generally, with \(r=|A|\), each unique grouped output belongs to at most \(r-2\) of the sets \(E_z\). Counting their incidences gives at least \(\lceil 2r/(r-2)\rceil\) distinct unique outputs of \(AB,C\). For \(r=4\) equality would require all four outputs to have exactly two rows, with each row used twice. Their row pairs form a four-cycle or two disjoint doubled edges.

Here is the exact combinatorial test behind (9). For any two distinct \(d_0,d_1\) and any \(s\ne1\), a word (9) is trivial if and only if some finite nonempty \(Y\) satisfies
\[
                         E Y\subseteq\{s,s^{-1}\}E Y.                \tag{10}
\]
Given such \(Y\), from a state \((y,i)\in Y\times\{0,1\}\) choose \(y'\in Y,\ j\in\{0,1\}\) and a sign \(\epsilon\) with
\[
                    y'=d_j^{-1}s^\epsilon d_i y.
\]
Continue at \((y',1-j)\). In a cycle of this finite directed graph the product of the successive left multipliers, last first, equals 1. Rotate the first \(d_j^{-1}\) to the end. Each neighboring factor \(d_{i_{\rm next}}d_j^{-1}\) equals \(t\) or \(t^{-1}\), as required.

Conversely, read the signs cyclically. For the factor \(t^{\delta_h}\) immediately to the right of \(s^{\epsilon_h}\), choose \(i_h,j_{h-1}\) with \(d_{i_h}d_{j_{h-1}}^{-1}=t^{\delta_h}\), using indices modulo \(m\). Then \(i_h=1-j_{h-1}\). Starting with \(y_1=1\), set \(y_{h+1}=d_{j_h}^{-1}s^{\epsilon_h}d_{i_h}y_h\). The product of multipliers is a cyclic rotation of the trivial word, so \(y_{m+1}=y_1\). At each \(y_h\) the outgoing and incoming steps cover the two different entries of \(E\). This proves (10) with \(Y=\{y_1,\ldots,y_m\}\). In the stated situation (10) contradicts (7).

This test is exact for the indicated crossed neighbors. For example in a free group on \(s,t\), take \(E=\{1,t\}\) and \(D=E\cup\{s,s^{-1}\}E\). Every word (9) is freely reduced and nonempty. Hence (7) holds although each member of \(E\) has both left neighbors. These finite sets illustrate the limits of (7) alone. They provide no bad triple.

## 14. Round 2. Beyond the size-11 bound

### Excluding \((3,4,5)\) and its reversal

This search uses the five trees of Section 10 directly. For each representative put \(a_0=b_0=1\), write \(a_1=x,\ a_2=y\), and determine the other three \(b\)'s by walking along the tree. All three prescribed doubles of \(AB\) must be active. At \(A,BC\), every unique pair \((a_i,q)\) uses exactly **two** lifts of \(q\). Their two middle entries must be the free pair at row \(i\), since any collision of \(a_i b\) in \(AB\) would change the first coordinate of the grouped pair. In particular the graph on \(C\) obtained by joining the two last entries of each such \(q\) has no vertex common to all edges, by (4) after reversal.

If this graph has two disjoint edges, use them as the right anchors. Their orientations and order can be chosen freely by naming the four distinct vertices. Otherwise choose two intersecting distinct edges. An edge avoiding their common vertex must meet both, so all three edges of a triangle occur. Each is labelled by an oriented free pair. At any vertex the two incident edges cannot use the same middle cell, since the resulting \(q\)'s would coincide and have at least three lifts. Name the triangle vertices \(0,1,2\) up to all six permutations. Fix \(c_0=1\) by right translation. An edge with \(b_i c_u=b_j c_v\) gives \(c_v=b_j^{-1}b_i c_u\). In the triangle branch the first two edges determine \(c_1,c_2\) and the code enforces the third equality and activity explicitly. Any remaining letters of \(C\) are free generators subject to the necessary constraints. Section 12's direction test on the three-row side is valid for the two anchored edges there, as equality of their directions up to sign would put \(A\) in a cyclic coset. The five-row side needs no such test on the two selected directions.

| Tree in Section 10, numbered from 0 | Disjoint cases | Triangles | Final clauses | Refinements | Fallbacks |
|---|---:|---:|---:|---:|---:|
| 0 | 3 | 6 | 320,412 | 10,249 | 1,021 |
| 1 | 6 | 16 | 645,887 | 2,036 | 203 |
| 2 | 6 | 16 | 674,999 | 2,816 | 320 |
| 3 | 6 | 13 | 1,432,589 | 32,690 | 9,871 |
| 4 | 6 | 16 | 781,717 | 3,524 | 290 |
| Total | 27 | 67 | 3,855,604 | 51,315 | 11,705 |

Both engines returned UNSAT at every index from 0 to 93. [audit_trees.py](audit_trees.py) enumerates left grids independently by choosing the entries in each row, checking connectivity and confirming coverage of all 408 labelled tables. It checks that the indicated right orbits partition all allowed oriented choices and that both anchored equations at each end hold formally. It also verifies the index, tree, shape and totals of the [first](trees-345.log), [middle](mid-trees-345.log) and [last](last-trees-345.log) log slices. See [the separate audit](tree-audit.log). The first job was stopped when its next index was already covered by the middle job. The two solver results are written only after each index has finished.

These jobs used the native helper with Python replay. After building it as in Section 12, the exact disjoint ranges can be rerun with the following commands. A single full run also suffices. The audit accepts the original three logs or these three disjoint reruns.

```powershell
$env:KOUROVKA_NATIVE='1'
python -B -u tree_search.py --stop 57 --log trees-345.log
python -B -u tree_search.py --start 57 --stop 72 --log mid-trees-345.log
python -B -u tree_search.py --start 72 --stop 94 --log last-trees-345.log
python -B audit_trees.py
```

Consequently a bad triple with first sizes \((3,4)\) must have **at least six last entries**. The two-generator group from Section 10 also has a restriction on its quotients. In Section 10 we may pass to \(H=\langle A\rangle\) by restricting the last factor to a single right coset. For every nontrivial homomorphism from \(H\) the projected triple is bad. Otherwise lift a uniquely represented image product to the three fibers. The first fiber has at most two elements since \(1\in A\) and the image of \(A\) generates a nontrivial group. Section 2 gives a unique product in these fibers, which would be unique in the original triple. Thus no nontrivial image of \(H\) satisfies \(U_3\). In particular \(H\) has finite abelianization and has no nontrivial amenable UP image. This conclusion for the \((3,4,r)\) family requires no minimality among counterexamples.

### The disjoint cases at \((4,3,5)\)

For these sizes the two-anchor enumeration gives 86 representatives. When the two selected \(AB\) edges are disjoint, every row of \(A\) already has a colliding cell. A unique pair at \(A,BC\) can therefore use at most two middle entries, and must use two by badness. In this branch prefer two disjoint active edges on \(C\) when possible. If those do not exist, the right edges have a triangle by the same argument as above. The `triangle_required` branch then asks for activity of a third edge on vertices 1 and 2 of \(C\). This preference is legitimate on the five-row side because the anchor selection there imposes no restriction on the two slopes, and the outer sizes are different. No such additional condition is used when the two selected \(AB\) edges meet.

The runs [0–70](checked-435a.log) and [73–84](checked-435b.log) both finished in both engines. [audit_435.py](audit_435.py) checks the 441 labelled choices, the 86 orbits and their formal anchor equations, and the two log slices. See [the audit log](audit-435.log). These runs exclude 83 representatives. In the three remaining descriptions put \(B=\{1,x,y\}\). The correspondence is

| Index | \(A\) | \(C\) |
|---|---|---|
| 71 | \(\{1,x^{-1},u,ux^{-1}\}\) | \(\{1,y^{-1},v,y^{-1}v,w\}\) |
| 72 | \(\{1,x^{-1},u,ux^{-1}\}\) | \(\{1,y^{-1},v,y^{-1}xv,w\}\) |
| 85 | \(\{1,x^{-1},u,uy^{-1}\}\) | \(\{1,y^{-1}x,v,y^{-1}xv,w\}\) |

For reproducibility the completed slices use

```powershell
$env:KOUROVKA_NATIVE='1'
python -B -u avoid_search.py 4 3 5 --stop 71 --log checked-435a.log
python -B -u avoid_search.py 4 3 5 --start 73 --stop 85 --log checked-435b.log
python -B audit_435.py
```

The remaining three indices did not yield an exclusion in the initial refinement loop. An early error handler also tried to read a stale CaDiCaL model after a refinement. That diagnostic has been removed. No failed job is used for either completed slice. [deeper.py](deeper.py) tests a larger collection of consequences on these three indices. It selects some comparisons involving the last column and the third row, substitutes under each comparison as an additional hypothesis, and runs the one-relator comparison pass on the resulting distinct words. The full list of hypotheses is replayed in Python for every added clause. The chosen comparisons are never assumed unconditionally. The commands are `python -B -u deeper.py 71`, `python -B -u deeper.py 72` and `python -B -u deeper.py 85` after building the helper.

The stronger pass completed [index 71](deep-71.log). Both engines returned UNSAT on 1,277,475 clauses after 52,435 refinements including 466 fallbacks. The total is therefore **84 of 86** for \((4,3,5)\). [Index 72](deep-72.log) and [index 85](deep-85.log) each reached the 100,000-refinement limit. They had 2,028,692 and 1,664,067 clauses respectively when stopped. Neither result establishes satisfiability or unsatisfiability. Running `python -B audit_435.py --deep` on the saved logs [confirms the coverage](full-audit-435.log) including the three two-pivot jobs. To regenerate those logs on this machine, pipe each of the three commands above through `Tee-Object -FilePath deep-71.log` with the corresponding index in the filename. An unresolved branch exits with a nonzero status.

### A short relation forced by the three residual descriptions

There is an additional paper reduction that does not depend on any search outcomes for indices 71, 72 and 85. Write
\[
 A=L_0\sqcup u L_1,\qquad
 C=R_0 v_0\sqcup R_1 v_1\sqcup R_2 v_2,\qquad
 (v_0,v_1,v_2)=(1,v,w),
\]
using the displayed pairs and the final singleton, so \(R_2=\{1\}\). The sets \(L_i,R_j,B\) are contained in \(J=\langle x,y\rangle\). Let \(H_{ij}=L_i B R_j\). The six blocks of outputs are
\[
                       u^i H_{ij} v_j,\qquad i=0,1,\ j=0,1,2.
\]

First form a graph on the three column indices by joining different columns whenever their blocks intersect, allowing any row indices. This graph must be connected. A component with fewer than three columns would give a bad triple after restricting \(C\) to these columns, contradicting the bound of 12. Each contact has the form
\[
              v_j=h^{-1} u^{\,i'-i} h' v_k,\qquad
              h\in H_{ij},\quad h'\in H_{i'k}.                       \tag{11}
\]
A spanning tree rooted at 0 expresses each of \(v,w\) by **at most two** steps of (11). Thus only \(x,y,u\) need remain as generators, with bounded word choices for the other two.

In addition, some product of **at most three** multipliers as in (11), each with exponent 0 or 1 and at least one with exponent 1, must equal 1. For this, partition the three columns into components using only contacts with \(i=i'\). For any component \(K\) the triple \(L_0,B,\bigcup_{j\in K}R_j v_j\) has a unique product by Section 2, since \(|L_0|=2\). Its other representation in the bad triple cannot come from a different column component in row 0. It must come from row 1. Draw an arrow from \(K\) to the component of this second representation. Each arrow uses exponent 1 in (11). There is a simple directed cycle, possibly a loop. Within each component on the cycle, connect the arriving and departing columns by a simple path of equal-row contacts, each with exponent 0. A component of size \(b\) contributes at most \(b-1\) internal steps and one arrow. The resulting closed walk therefore uses at most three steps. Substitute around the walk and cancel its initial column representative on the right to get the asserted relation. If the cycle is a loop then \(u\in J\).

The same directed-cycle argument works with any number of column blocks and any two disjoint pieces of \(A\) for which the first piece always gives a unique triple on restrictions of \(C\). The word bound becomes the number of column blocks.

### Restricting the short relation further

The following independent argument narrows the possible contacts in the three displayed forms. Include **every** contact from row 0 to row 1 as an arrow between the equal-row components. Then
\[
                    J\cap u J u^{-1}\ne\{1\},                         \tag{12}
\]
and the graph must have a loop or a directed two-cycle. Thus the positive relation above can be chosen to have degree at most **two** in \(u\), still with at most three steps in total. The final part uses a 240-case check with no SAT solver.

For \(a=x,b=y\) or \(a=y,b=x\), the grid \(\{1,a^{-1}\}B\) has the five labels
\[
                    P(a,b)=\{1,a,a^{-1},b,a^{-1}b\}.
\]
Only 1 is double. Any further collision would put \(B\) in the cyclic group generated by \(a\), by cancellation and torsion-freeness. A three-element subset of a cyclic group is excluded by the segment criterion of Section 3, after translating the minimum exponent to zero. In particular the four singleton labels have left differences generating \(J\), since \(b(a^{-1}b)^{-1}=a\) and \(ba^{-1}\) are among them.

If \(u\in J\), (12) is immediate. Otherwise no arrow stays within a component, by (11). Within each component all the \(v_k\) are in a common right coset of \(J\). If there are three components, the four singleton labels of \(L_0 B w\) must be matched in just two possible opposing components. Two distinct matched outputs in the same opposing component have nonidentity left difference in both \(J\) and \(uJu^{-1}\). For two components, choose a component consisting of one column \(j\). Its row-0 block has at least two unique outputs. This is clear for \(j=2\). For \(j=0,1\) normalize its right pair to \(\{1,d\}\). The five points of \(P(x,y)\) occupy at least two runs under right multiplication by \(d\), since one run would put \(1,x,y\) in a single cyclic coset containing 1. Each run gives two unique pairs at \(P(x,y),\{1,d\}\), of which at most two in total can use the double label 1. Two distinct full unique outputs therefore remain. They must both be matched in the other component, giving (12) as before.

Suppose now that neither a loop nor a two-cycle exists. Since every component has an outgoing arrow, the whole graph is a directed three-cycle, with all three columns separate. Each block can intersect only its designated opposite block. The four singleton outputs of \(L_0 B w\) meet a single row-1 block, so their left differences give \(J\subseteq uJu^{-1}\). The four singleton outputs of \(u L_1 B w\) give the reverse inclusion. Thus \(u\) normalizes \(J\), and the positive relation of degree three gives \(u^3\in J\). The group \(\langle J,u\rangle\) contains all the original entries by (11). It must be nonamenable by Section 1, so its subgroup \(J\) of index at most three is nonamenable as well.

Consider the row-1 block paired with \(L_0 B w\). After removing the outside translations, and interchanging \(x,y\) if needed, this block has form
\[
                  \{1,a^{-1}\},\quad\{1,a,b\},\quad
                  \{1,b^{-1}a^e\},\qquad e=0\text{ or }1.
\]
One may invert the ratio of a right pair by right translation. Put \(d=b^{-1}a^e\). The products of \(b,a^{-1}b\) by \(d\) already lie in \(P(a,b)\). There are no further overlaps of \(P(a,b)d\) with \(P(a,b)\). Indeed \(a^k d=a^h\) would make \(J\) cyclic, and \(a^k d=a^{-i}b\), for \(k=-1,0,1\) and \(i=0,1\), would give
\[
                         (b a^{-e})^2=a^{\,i+k-e}.
\]
The exponent is between \(-2\) and 2. For \(0,\pm1\) the group is cyclic, using torsion-freeness at 0. For \(\pm2\) the common square is central, and quotienting by it gives a group generated by two involutions or their images. That quotient is virtually cyclic, so \(J\) is amenable, again impossible.

The five singly represented outputs of the block are therefore
\[
                  S_e=\{a^{1-2e}, b,a^{-1}b,
                              a b^{-1}a^e,a^{-1} b^{-1}a^e\}.
\]
All must lie in the opposing five-element set. This makes \(S_e\) a left and right translate of \(P(x,y)\). Hence some ordering \(i,j,k,l,m\) of \(S_e\) satisfies
\[
                        ji^{-1}=kj^{-1}=ml^{-1}.                     \tag{13}
\]
For \(P(x,y)\) use the ordering \(x^{-1},1,x,x^{-1}y,y\). Left translation conjugates all three differences equally.

[verify_cycle.py](verify_cycle.py) checks (13) in both shapes and every permutation. For each assignment it starts with \(ji^{-1}jk^{-1}\) and \(ji^{-1}lm^{-1}\) as relators. It derives an amenability certificate in at most two rounds of multiplying the inverse of one rotated relator by another. It uses the torsion-free reductions of Section 7. To test a single consequence it can change the generating pair by replacing one letter by its product on either side with the other letter or its inverse. The change is invertible, so a relation in the changed alphabet still holds for a generating pair of \(J\).

The certificate types have elementary justifications. A letter occurring only once makes the group cyclic. A nonempty reduced relator of length at most four either uses one generator, has a letter occurring once, or uses each twice. In the last case adjacent equal letters give the common-square argument, and alternating letters give a square of a product, a commutator, or the relation inverting a generator by conjugation. All force amenability. Finally a conjugation \(p^{-1}q p=q^k\) makes the normal closure of \(q\) an increasing union of cyclic groups, with cyclic quotient. The script requires an explicit consequence of one of these types for each of the 240 assignments. The [log](cycle-check.log) records the counts from `python -B verify_cycle.py`. This excludes the directed three-cycle with no shorter directed cycle.

### A subgroup index bound for case 72

There is a further conditional restriction on the second line of the table. Put \(H=\langle J,u\rangle\). If \(J\) is nonamenable, then
\[
                              [H:J]\le3.                              \tag{14}
\]
The argument uses both shapes \(S_0,S_1\), which is why the mixed choice of the two right ratios in line 72 matters.

Assume \(u\notin J\) and put \(K=J\cap uJu^{-1}\). By the preceding short relation we have \(u^{-1}\in JuJ\), since a loop is impossible. Thus the two double cosets of \(u\) and \(u^{-1}\) agree. If \(K=J\), then \(u^{-1}Ju\subseteq J\), and writing \(u^{-1}=a u b\) with \(a,b\in J\) gives \(uJu^{-1}\subseteq J\) as well. Hence \(u\) normalizes \(J\), \(u^2\in J\), and the index is two. Suppose instead \(K\ne J\).

Group the five last entries by their right cosets \(Jv_j\). Each displayed right pair is in a single coset. Row-0 outputs from one coset can only be matched outside that coset by row 1. A match \(h v_j=u h' v_k\) forces \(Jv_k=Ju^{-1}h v_j\), a coset depending on \(h\) exactly through \(Kh\). There must be at least two column cosets because the row-0 half always has a unique product. If there are two, use the smaller column coset, of size one or two. Its row-0 singleton labels before multiplying by \(v_j\) are either
\[
                   U=\{x,x^{-1},y,x^{-1}y\}
\]
or one of \(S_0,S_1\) with \((a,b)=(x,y)\). The overlap calculation above applies by nonamenability of \(J\). In each case their left differences generate \(J\), but all must be matched in one opposite coset, forcing those differences into \(K\). Thus there are three distinct column cosets.

Now \(U,S_0,S_1\) must each occupy exactly two right cosets of \(K\). There are at most two opposite column cosets and one would force \(K=J\). On \(K\backslash J\) write \(o=K\), \(p=ox,\ q=ox^{-1},\ r=oy,\ s=qy\). The three two-element sets are
\[
 \{p,q,r,s\},\qquad
 \{p,r,s,p y^{-1},q y^{-1}\},\qquad
 \{q,r,s,p y^{-1}x,q y^{-1}x\}.
\]
If \(p=o\) then \(q=o\) and \(r=s\ne o\). The second set gives \(oy^{-1}=r\), and the third gives \(rx=r\) since \(ox=o\). Thus \(\{o,r\}\) is invariant. If \(p\ne o\) then \(r\ne s\), so \(p,q\in\{r,s\}\). Were \(p\ne q\), the second set would contain \(r y^{-1}=o\) as well as \(r,s\), impossible. Therefore \(p=q\), and \(x\) interchanges \(o,p\). If \(p=r\), the second set forces \(s=o\). If \(p=s\), the third forces \(r=o\) since \(p y^{-1}x=px=o\). In both cases \(\{o,p\}\) is invariant under \(x,y\). Transitivity proves \([J:K]=2\).

[check_cosets.py](check_cosets.py) independently tests this last permutation argument by enumerating the equality patterns of the nine point names \(o,p,q,r,s,p y^{-1},q y^{-1},p y^{-1}x,q y^{-1}x\). Each partial action must be an injective function on the named points where it is specified. Of the 21,147 partitions only three pass the action and cardinality tests. In each the two points are closed under both generators. This [check](cosets.log) uses no bound on the size of the surrounding coset space.

Finally join each right coset \(Jv\) to the cosets \(Ju^{-1}h v\) with \(h\in J\). This is a well-defined undirected graph because \(JuJ=Ju^{-1}J\). It has degree \([J:K]=2\) and is connected since \(J,u\) generate \(H\). Each of the three column cosets has both neighbors among the three, by the two occupied cosets just proved. Hence the graph has exactly three vertices. This proves (14). The next argument handles the square exceptions without assuming nonamenability of \(J\).

**Removing the nonamenability assumption on \(J\).** In fact (14) holds unconditionally in case 72, and \(J\) itself must be nonamenable. If neither right pair produces an extra overlap, the argument for (14) is unchanged. By the overlap calculation, the only noncyclic possibilities that need separate treatment are
\[
                  y^2=x^2,\qquad (y x^{-1})^2=x^{-2}.
\]
The second reduces to the first by replacing \(A,B\) by \(Ax,x^{-1}B\), using \(X=x^{-1},\,Y=x^{-1}y\) as generators and right translating \(C\) by \(v^{-1}\) to exchange the right pairs. Indeed \(Y^2=X^2\) in this case, and \(Y^{-1}=y^{-1}x,\ Y^{-1}X=y^{-1}\).

Suppose \(y^2=x^2\), and put \(d=y^{-1}x\). We have \(y=xd^{-1}\) and \(x^{-1}dx=d^{-1}\). Every member of \(J\) has a unique normal form \(x^i d^j\). In fact \(d\) has infinite order, and \(x^i=d^j\) forces \(j=0\) by conjugating by \(x\), then \(i=0\). The height \(i\) is additive, and \(J\) is virtually abelian. Since \(H\) is nonamenable, \(u\notin J\) and \(K\ne J\). Direct multiplication replaces \(S_0\) by the three singleton labels
\[
           T_0=\{x,y,x^{-1}y^{-1}\},
\]
and leaves \(S_1=\{x^{-1},xd^{-1},d^{-1},xd,x^{-1}d\}\) unchanged.

If there are three column cosets, \(U,S_1\) still each occupy two \(K\)-cosets. With the same point names as before we now have \(p x=r y\). If \(p=o\), then \(oy^{-1}=r\) by this equality, and the \(S_1\) test gives \(rx=r\). If \(p\ne o\), we again have \(p,q\in\{r,s\}\) with \(r\ne s\). If \(p\ne q\), the two points \(p y^{-1}x,q y^{-1}x\) would be \(p,o\) in some order, contradicting the \(S_1\) test. Hence \(p=q\). When \(p=r\) we have \(s=p y=r y=p x=o\), and when \(p=s\) the \(S_1\) test gives \(r=o\). Thus \([J:K]=2\). The extra check in [check_cosets.py](check_cosets.py) uses the tenth name \(px=ry\) and omits the \(S_0\) test. Only three of the 115,975 partitions survive. Also \(T_0\) occupies both cosets, since in a quotient of order two equal images of \(x,y,x^{-1}y^{-1}\) would all be trivial. As before this would give \([H:J]=3\), impossible for amenable \(J\).

With two column cosets the smaller one has to be exactly \(\{1,y^{-1}\}\), since the differences of \(U\) or \(S_1\) generate \(J\). All of \(T_0\) must meet the one opposing row-1 coset. Consequently \(K\) contains the left differences of \(T_0\), in particular \(yx^{-1}=d\) and \(x^{-1}y^{-1}x^{-1}=x^{-3}d\). As \(K\ne J\), it equals the kernel of height modulo three, which has prime index three.

Right translate the other column coset by \(v^{-1}\), obtaining \(\{1,d,h\}\) with \(h=w v^{-1}\in J\). Put \(P=P(x,y)\). All singleton labels of the row-0 triple with this last set have to lie in one \(K\)-coset. At least one of \(xd^{-1},xd\) is still single. Indeed both are single before adding \(h\), and covering both by \(P h\) would require two points of \(P\) at equal height with left difference \(d^{\pm2}\), whereas the only such differences between distinct points are \(d^{\pm1}\). Thus all surviving singletons must have height 1 modulo three. In particular \(x^{-1},x^{-1}d,d^{-1}\) must all belong to \(Ph\). Comparing heights \(-1,0\) with those of \(P\) gives height \(-1\) or 0 for \(h\). Height 0 leaves only one point of \(Ph\) at height \(-1\). At height \(-1\), write \(h=x^{-1}d^j\). The two height-\(-1\) points of \(Ph\) have exponents \(j,j+1\) of \(d\), so \(j=0\). But the height-zero points are then \(1,d\), missing \(d^{-1}\). This contradiction eliminates the square exception and proves the unconditional claim. As a second check, [check_cosets.py](check_cosets.py) uses exact integer pairs for the normal forms. Only 15 choices of \(h\notin\{1,d\}\) can hit a previous singleton, as enumerated from \(P^{-1}S_1\). In each case the surviving singletons occupy at least two height classes modulo three.

## 15. What remains open

At total size 12, up to reversal, the unresolved triple sizes are \((4,3,5),(4,4,4),(3,5,4),(3,6,3)\). The case \((3,3,6)\) is excluded by Section 9, \((3,4,5)\) by Section 14, and every size-two middle case at that total by Section 4. The residual entries in Section 14 refer only to \((4,3,5)\). They are necessary forms. No realization in a UP group or counterexample is known from these checks.

For a further attack on case 72 one can test the transitive coset actions of degrees one, two and three from (14) before imposing the spanning-tree equations. For case 85 the contact restriction (12) and the degree-two relation still apply. No index bound for that case is claimed.

The argument in Section 9 needs \(SF(P,Q)\subseteq P\) for one common set of shifts \(S\). A double lift of each active label supplies shifts depending on that label. Finding a single common row would suffice, but when the three possible row pairs all occur their intersection is empty. Section 10 describes the resulting obstruction with four middle entries. The uniform expansion lower bounds in Sections 1 and 10 are compatible with nonamenability. Section 11 gives a consequence of a positive answer, with no converse established. None of these facts proves a fundamental barrier.

There is still no general implication from \(U_2\) to \(U_3\), or from \(U_2\) to arbitrary \(U_n\), in this work. The finite exclusions are necessary size bounds. The search does not verify binary UP of an infinite group by checking finitely many products.
