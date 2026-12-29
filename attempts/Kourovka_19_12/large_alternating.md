# Every sufficiently large alternating group

**Round 3 theorem (paper proof).** There exists an absolute \(n_0\) such that \(A_n\) is conjugacy-expansive for every \(n\ge n_0\). The assertion includes every choice of target class and every normal subset. The proof uses Theorem 2 of the September 2026 preprint of Keller, Lifshitz, Marmor and Sheinfeld. It gives no practical upper bound for \(n_0\). In particular the finite verification through 37 does **not** complete a proof for every degree.

The main point is a degree estimate **for a single vertex**, measured against the number of possible input partitions of comparable complexity. A product on an auxiliary set makes several output cycles just beyond the typical largest part of a partition. Each has many possible lengths. When many input letters are fixed we can form these cycles using only about 65 percent as many letters from long input cycles. The gain in the number of choices then exceeds the loss from using a smaller partition on the rest. A bounded number of final cuts and joins costs only a fixed power of the input support.

## 1. Classes, coverage and notation

Use the symmetric relation of [the reduction](solution.md), with target \(C\ne1\). Its vertices are the actual \(A_n\)-classes. It suffices that every independent set has at least as many neighbors as vertices. In particular, a vertex with a loop is absent from every such set. The identity target is immediate by inversion.

We use these three inputs.

* By [Keller, Lifshitz, Marmor and Sheinfeld, Theorem 2 and its cycle-count formulation](https://arxiv.org/pdf/2609.31453#page=2), there are \(c>0\) and \(N_0\) such that for \(d\ge N_0\), every \(A_d\)-class with at most \(cd\) cycles has square containing every nonidentity element of \(A_d\). Count fixed points as cycles. Take \(c<1/10\), decreasing it if needed.
* On \(D\) letters, let three symmetric-group types have compatible signs (the product of the first two signs is the third). Suppose that two have at most a fixed constant number of parts below 5, and the third has at most a fixed constant number of fixed points. For all sufficiently large \(D\), the product of the first two classes contains the third class, in **any** ordering. Indeed the character bound of [Larsen and Shalev](https://doi.org/10.1007/s00222-008-0145-7), in the uniform form restated in [Teyssier and Thévenin, Theorem 1.3](https://arxiv.org/pdf/2411.04347#page=5), controls the three character values in absolute value by powers of the degree with exponents at most \(1/5+o(1),1/5+o(1),1/2+o(1)\). In their orbit growth sequence the cumulative exponent below the indicated cutoff is \(O(1/\log D)\), and the total is 1. In the Frobenius product sum the trivial and sign characters contribute 2. The absolute sum for the others is at most \(\sum_{\chi\ne1,\mathrm{sgn}}\chi(1)^{-1/20}=o(1)\) by the symmetric-group Witten zeta estimate of Liebeck and Shalev, also stated in [Keller et al., Theorem 10](https://arxiv.org/pdf/2609.31453#page=5). We call this the **three-type estimate**.
* Write \(p(u)\) for the partition number, \(p(0)=1\), and \(a=\pi/\sqrt6\). We use the [Hardy–Ramanujan formula](https://doi.org/10.1112/plms/s2-17.1.75)
  \[
          p(u)\sim \frac{\exp(2a\sqrt u)}{4\sqrt3\,u}.
  \]

A split type consists of distinct odd parts, so has at most \(\sqrt n\) cycles. Thus **every split input class has a loop** for sufficiently large \(n\), even for a split target and even if the input and target have the same type. We henceforth consider only nonsplit inputs without loops. If \(x,\sigma\) have the input and target types and \(y=x\sigma\), then \(x^{-1}y=\sigma\). Inversion preserves a nonsplit class. An odd simultaneous conjugation if necessary selects the specified half of the target, preserving the input class. Thus each **distinct output type** gives at least one actual neighbor, whether or not the output splits. In particular a type loop here gives an actual loop.

Fix \(K\ge\max(100,10/c)\) an integer, and put \(\eta=c/10\). Use the following notation.

| Quantity | Meaning |
|---|---|
| \(m,t\) | Target support and number of nontrivial target cycles |
| \(\mu_1\ge\cdots\ge\mu_t\) | Their lengths, summing to \(m\) |
| \(s\) | Input support |
| \(L\) | Sum of the input parts of length at least \(K\), called long parts |

If \(m\) is large and the input has no loop, then
\[
                         L<(1-\eta)m.                         \tag{1}
\]
In fact take all the long parts and add shorter parts until their combined size is at least \(m\), if needed. If their combined sign is odd add a remaining even part, which exists since the full input is even. For \(L\ge(1-\eta)m\) this selects an even type on \(d\ge m\) letters with at most \(L/K+\eta m+2K\le cd\) cycles for \(m\) large. Its square covers the target restricted to those letters, padded with fixed points. On the other letters take inverse factors. This gives a type loop. The same proof for any \(m>0\) shows that \(L\) is bounded by \(\max(m,N_1)\) at a loopless input, for a suitable absolute \(N_1\), since for \(L\ge m\) only a possible parity correction is needed.

### Sparse range

For completeness it suffices here to treat \(n\ge 10 K^2 m\) for large \(n\). Then at a loopless input \(L\le n/2\) by the preceding bound, so some length \(d<K\) occurs at least \(m\) times. Replace \(m\) copies of \(d\) by the multiset \(d\mu\). The target acts on one marked letter from each of these cycles, joining them in groups. These outputs are injective on loopless inputs.

Here is the argument, also used in [Round 1, §5.1](alternating.md). For fixed \(d\) the replacement is reversible. For a collision at \(d<e\), the input using \(d\) contains the multiset difference \(e\mu\setminus d\mu\). Match equal occurrences \(e\mu_i=d\mu_j\) maximally by value, drawing \(i\to j\). There result disjoint strictly increasing chains. For each chain ending in \(b\) its total mass is less than \(eb/(e-d)\le eb\). The unused \(eb\) occurs in that input. Consequently we can pack every target cycle into individual input parts without overfilling any. This gives a loop by [the elementary packing construction in §5](alternating.md), a contradiction. Only that construction for groups assigned to **one** part each is needed here. In brief, an even local target on \(u\) letters is a product of two \(u\)-cycles by the one-face lemma below. For an odd local target shorten an even cycle by one, construct \(x'\sigma'=y'\) with both outer types long cycles on \(u-1\) letters, then add \(v\) fixed and take \(x=x'(v\,w),\ \sigma=(v\,w)\sigma'\) with \(w\) in the shortened target cycle. Now \(y=x\sigma=y'\) has \(v\) fixed and \(\sigma^{-1}v\) in the other cycle. On the second member of a pair of odd groups invert \(x,y\) and recompute \(\sigma=x^{-1}y\), so \(\sigma v\) is in that other cycle. With fixed letters \(u_1,v\) in the first and second groups, conjugate the combined \(\sigma\) by \((u_1\,\sigma v)\). The output is right multiplied by \((\sigma^{-1}u_1\,v)(u_1\,\sigma v)\), restoring both full lengths. The even total sign permits pairing all odd groups.

Thus we may assume for the rest of the proof
\[
                 m>n/(10K^2),\qquad m-L>\eta m.              \tag{2}
\]
In particular \(m\) tends to infinity with \(n\), and \(m-L\) exceeds a positive constant times \(s\).

## 2. The reserved images and the required degree

Reserve images for **all** types of support \(s\le t\), including the identity. They are nonsplit for large \(n\), since \(t\le n/2\). Choose one point in each nontrivial target cycle. Write the nontrivial input parts in decreasing order and pad the list by ones to a list of **sum** \(t\). Use these numbers as successive group sizes in the decreasing list \(\mu\). Let the input permute the chosen points cyclically within each group, fixing all other letters. This makes one output cycle per group of length the sum of its target lengths. The sums are already nonincreasing, because both lists were nonincreasing. Read them in order and recover the consecutive group sizes by consuming \(\mu\) up to each specified sum. This is unique by positivity, including at tied sums. This recovers the input. Every reserved output has **exactly \(n-m\) fixed points**.

We will prove the following estimate for every loopless input with \(s>t\). For all sufficiently large \(n\), the number of distinct output types with fixed-point count different from \(n-m\) is at least
\[
                    W(s,L)=(s+1)^{K+4} p(L).                 \tag{3}
\]
This suffices. In an independent set first use the reserved images for its members with \(s\le t\). For the remaining set \(J\ne\varnothing\), take a vertex maximizing \(W\), with maximum \(W_*\). There are at most \((s+1)^K p(L)\) nonsplit types with any given pair \(s,L\), by listing multiplicities of lengths \(2,\ldots,K-1\) and the long partition. The number of ones is determined. Therefore
\[
 |J|\le W_*\sum_{s\ge1}\sum_{L=0}^s (s+1)^{-4}
      = W_*\sum_{s\ge1}(s+1)^{-3}< W_* .
\]
That single vertex has enough neighbors outside the reservations. This proves Hall's condition for independent sets and hence the desired assertion once (3) is established. It does not require these new neighbors to have loops.

If \(s\) is bounded and \(s>t\), then \(\mu_1\ge m/t\) tends uniformly to infinity. Put the whole nontrivial input on a cycle of length \(D=\mu_1\). On these \(D\) letters each type \((D-1-h,h,1)\), \(2\le h<(D-1)/2\), is possible as the output. Indeed the input has \(D-r\) cycles for even transposition length \(r\ge2\), so the one-face lemma applied to the input and that three-part type gives a \(D\)-cycle. Invert the input factor to read this as the required product. All other target cycles remain unchanged. These outputs have an extra fixed point and their number tends to infinity, whereas (3) is bounded. It remains to prove (3) uniformly for \(s\to\infty\).

## 3. Elementary product lemmas

**One-face lemma.** For two partitions on \(D\) letters of lengths \(p,q\), a product which is one \(D\)-cycle exists when
\[
                 p+q\le D+1,\qquad D+1-p-q\equiv0\bmod 2.
\]
To see this, use black and white vertices with the prescribed degrees and number the edges of a bipartite multigraph. Cyclic orders of incident edges are the two permutations. Walking to white, turning there, returning to black and turning there applies their product, so a single face means a long cycle.

Suppose \(p\le q\) with \(p\) black. Choose positive black tree degrees at most their prescribed degrees, of the same parity at each vertex, summing to \(p+q-1\). The minimum is \(p+\#\{\text{even black degrees}\}\le 2p\). If \(p=q\) then \(D\) is odd so the minimum is at most \(2p-1\). The maximum is \(D\) and increments of two suffice. On the white side just take positive degrees within the bounds with that same sum. Such bipartite tree degrees are realizable by successively removing a leaf and decrementing a degree larger than one on the other side, with stars as terminal cases. A tree has one face. Insert remaining edges in pairs with the same black endpoint, assigning the remaining white incidences arbitrarily. The first splits the face in two, with a corner at that black endpoint on each. Start the second at the corner opposite the face of its white endpoint. It rejoins the faces. This proves the lemma in either parity of \(D\).

**Two required incidences.** We need the following refinement only as \(D\to\infty\). In the first partition suppose
\[
 .30D\le p\le .42D,\qquad
 \#\{\text{non-singleton parts}\}\le .03D .
\]
In the second suppose \(q\le D/2+1\). Under the same sum and sign conditions we may require up to two specified pairs of cycles, one of each color per pair, to intersect. The specified first-color cycles have length at least 6. The second-color cycles are distinct, except that when \(q=1\) no such distinctness is required.

For \(q=1\) the incidence is automatic. For \(q\ge5\) we will arrange that each specified first-color vertex has degree at least 3 in the tree. If \(q\ge .10D\) impose the parity condition on the first color. Its minimum sum even after these lower bounds is at most \(p+.03D+4\le p+q-1\). Otherwise impose parity on the second color, whose minimum sum is at most \(2q\le p+q-1\). In this latter case the first-color side without parity needs \(q-1\) available increments above one per vertex, so when \(2\le q\le4\) this argument alone need not suffice.

For clarity, the following handles **all** \(q\le4\) separately. Use the second color for parity. With no requests the original lemma suffices. Otherwise choose the first requested first-color vertex as center of a star to all second-color vertices, and reserve the other first-color vertices as leaves to fill the chosen second-color degrees. If both requests use the same center, the star works. If the second request uses a different first-color vertex \(v\) and its requested second-color vertex \(w\) has tree degree at least two, attach \(v\) there as one of its leaves. If \(w\) has tree degree one, let \(w_0\) be any second-color vertex of tree degree at least two, which exists since \(p>1\). Replace the star edge to \(w\) by \(v\)--\(w\) and attach \(v\) also to \(w_0\). The center retains all other star edges. Fill the remaining degrees with first-color leaves. All capacities and the first request are respected.

For \(q\ge5\), in the case without first-color parity the desired at most four extra increments are available. Choose a tree as above. To add a missing incidence \(v\)--\(w\), delete an off-path edge at \(v\), avoiding the previously protected edge, and the last edge along the path from \(v\) to \(w\). Connect \(v\) to \(w\) and join the other two freed endpoints. The result is a tree of the same degrees. The last deleted edge cannot be protected since the requested second-color vertices are distinct. The degree at least three allows the off-path choice. Complete the rotation system by pairs as before. Thus all incidences hold.

**Joining products.** On disjoint sets with permutations \(x,\sigma\), suppose a chosen \(x\)-cycle meets a chosen \(\sigma\)-cycle in each set. For a transposition \(\tau\) between the two intersection points replace
\[
                         (x,\sigma)\longmapsto(x\tau,\tau\sigma).
\]
This joins both pairs of cycles while keeping \(x\sigma\) unchanged. The joined cycles contain all old letters of their constituents, so further incidences survive. Across a boundary where only one factor must be joined, use a single transposition in that factor. If two joins must be made without incidence information use two separate transpositions. Each such single change alters the product by a transposition up to choice of side and conjugation. It joins two output cycles or splits one, changing the histogram of cycle lengths in \(\ell^1\) by at most 3 and the number of fixed points by at most 2.

## 4. Partition counts and bounded losses

All asymptotic estimates below are uniform in \(n,m,L\) subject to (2) and \(s\to\infty\). Constants may depend on \(K\). Fix
\[
          k=1000(K+1),\qquad
          B=\left\lceil\frac{.56}{a}\sqrt{s}\log s\right\rceil .
\]
In particular \(kB=o(s)\). The \(k\) large cycles we will vary have lengths at least \(B\).

For any sufficiently large \(D\le s\), either prescribed sign and \(h=0\) or \(100\), there are
\[
                     \gg p(D)/(s+1)^4                         \tag{4}
\]
partitions of \(D\) of that sign with exactly \(h\) ones and all other parts in \([5,B)\). Here and below the implied lower-bound constants are positive. To see this, the proportion of partitions of any \(u\le s\) having a part at least \(B\) is at most \(\sum_{j=B}^u p(u-j)/p(u)=o(1)\), uniformly. For \(u<B\) it is zero. For \(u\ge B\) the terms with \(j\le u/2\) have sum \(O(\sqrt u \exp(-aB/\sqrt u))=O(s^{-.06})\) by the partition formula. The rest contribute \(O(u^2\exp(-2a(1-1/\sqrt2)\sqrt u))\).

Start with a partition of \(D-h-30\) below the cutoff. For each \(i=1,\ldots,4\) replace each group of five parts \(i\) by one part \(5i\), retaining a record of the original four multiplicities. Remove the remaining parts below 5, of mass \(e\le40\). Add \(h\) ones, then either \(30+e\) or \(5,25+e\), choosing the sign. The record permits inversion, since it determines \(e\), and the choice of one or two inserted parts can also be recorded in a bit. The number of records is at most \(2(s+1)^4\), and \(p(D-h-30)\gg p(D)\), proving (4).

We first construct disjoint products on three sets of letters.

1. A set of \(W_0=O_K(B)\) letters gives a family of varying large cycles, called the **first block** below.
2. A set of \(D\le L\) letters uses the remaining long input parts, possibly with a single truncated part. Use the next \(D\) letters of the moved target cycles in a fixed order, cutting a cycle at the end if necessary. The first block may also have left a cut target cycle. Thus this set has at most two target singletons. By the three-type estimate we can specify every output in (4) of the required sign. Call this the **second block**. If \(D\) is below the fixed threshold for that argument, use any one product, which still gives \(\gg p(D)/(s+1)^4\) choices. This small-\(D\) exception is used only when control of the fixed-point count will come from the first block. Its parts are below \(B\) for large \(s\).
3. On the rest take any one product of the remaining types. It is held fixed as the large cycles and second-block output vary.

In all uses, the first block takes only moved target letters, and (2) ensures \(W_0+D\le m\) for sufficiently large \(s\). The types of the input and target left after the first block are independent of the choices. At most one input cut and two target cuts between these three sets need to be restored. Internal joins of the first block will have **zero** effect on its output. Thus at most three single changes in §3 are needed outside it.

We always arrange two versions with numbers of fixed points before restoration differing by more than 12, with the same lower bounds on counts for each version. In each version that number is constant. Choose a version more than 6 away from \(n-m\). Its final outputs all avoid the reserved images. The variable part before restoration has mass \(W_0+D\le 2s\). Project the final histogram onto coordinates \(1,\ldots,2s\). The projection of the original histogram differs by at most nine unit changes, so there are at most \((4s+1)^9\) possibilities for it given a final type. Subtract the fixed third-block histogram on these coordinates. This recovers the entire first- and second-block union up to that multiplicity. This argument is uniform even if \(n\) is much larger than \(s\).

## 5. First block when many short nontrivial input cycles are available

Suppose \(L<.9s\). Some \(2\le j<K\) occurs in the input at least \(.1s/K^2\) times. We only use \(j\)-cycles in the first block, so \(D=L\). We give \(\gg B^{k-1}\) different first-block choices recoverable after union with a second-block output. We will repeatedly use a simple count. Choose integers \(v_i\) independently in
\[
      [1.02iB,\ 1.02iB+.01B]\quad(1\le i<k)
\]
and fix \(v_0=0\) and \(v_k\) in its analogous interval. Then \(M_i=v_i-v_{i-1}\) are in \([1.01B,1.03B]\). Even if each free interval is restricted to a positive constant times \(B\) choices, we obtain \(\gg B^{k-1}\) distinct **multisets** of \(M_i\), since the order costs at most \(k!\).

**Many short target cycles.** If lengths \(2,3,4\) together carry at least half of \(m\), some \(b\) among them occurs at least \(m/24\) times. On \(jb\) letters take \(x\) of type \(j^b\) and \(\sigma\) of type \(b^j\) so \(y=x\sigma\) fixes a chosen letter \(v\). Just prescribe \(\sigma v=x^{-1}v\ne v\) and complete its cycle and the others. The letter \(\sigma^{-1}v\) belongs to a different \(y\)-cycle of length \(l\ge1\). Call the other output parts \(R\).

From \(u\) such blocks we can make output parts \(u,lu\) and \(u\) copies of \(R\), keeping both factor types. For two disjoint products with marked letters \(v,w\), conjugate the combined target by \(\tau=(v\,w)\). This right multiplies their output by
\[
                (\sigma^{-1}v\,\sigma^{-1}w)(v\,w).
\]
It joins the two marked cycles and separately their two predecessor cycles. The new predecessor of \(v\) is the old predecessor of \(w\), so induction applies.

Use this operation for \(u=M_i\) separately for each \(i\). The number of elementary blocks used is \(v_k\), fixed. Set aside 100 additional elementary blocks. Leave these unjoined in one version and join them in pairs in the other. The numbers of fixed points differ by at least 100. After subtracting the fixed extra outputs and \(v_k\) copies of \(R\), the large parts form \(T\sqcup lT\) for \(T=\{M_i\}\), and the parts below \(B\) are exactly the second-block output. The map \(T\mapsto T\sqcup lT\) is injective, by halving multiplicities if \(l=1\), or successively removing the smallest element and its multiple if \(l>1\). The cost \(W_0=jb(v_k+100)\) is \(o(s)\).

**Many long target cycles or much mass in them.** Otherwise order the target cycles of length at least 5 first. Take \(W_0\) the least multiple of \(j\) at least \(v_k+4B\), cutting the last target cycle if needed. There is ample mass by (2). By the three-type estimate, the \(j\)-cycles and this target portion can yield all outputs of the following form with the correct sign. Use \(M_1,\ldots,M_k\), then \(h=0\) or \(100\) ones, and make \(W_0-v_k-h\) into one part or two nearly equal parts to get that sign. Both options use only additional parts above \(B\) for large \(s\). The additional multiset is fixed within either version, so subtracting it recovers the large parts and the second-block output. This completes the case \(L<.9s\).

## 6. First block when most moved input letters lie in long cycles

Let \(L\ge .9s\). If some length \(2\le j<K\) occurs at least \(\gamma s\) times for a sufficiently small fixed \(\gamma>0\), the preceding first-block construction applies verbatim, still with \(D=L\). Otherwise there are at least \(\gamma s\) input fixed points. Indeed \(n-L\ge m-L>\eta s/(10K^2)\) by (2), whereas the total short mass would be at most \(\gamma K^2s\) if no short length were this frequent. One can take \(\gamma=\eta/(20K^4)\).

Take the list of moved target cycles, viewed as consecutive intervals. Choose \(v_i\) in the intervals of §5, **strictly inside** target cycles, including a fixed \(v_k\). Each free interval has \(\gg B\) admissible choices since no two consecutive positions are cycle boundaries. Keep just one parity of the index of the cycle cut by \(v_i\) in each interval, retaining \(\gg B\) choices. On each interval of length \(M_i\) temporarily close each cycle fragment into its own cycle. The number \(q_i\) of these target parts, including any singletons, is the difference of the indices of the ending and starting cycles plus one, taking the initial index to be 1. Thus its **parity is fixed**, and \(q_i\le M_i/2+1\).

Independently view the long input parts as consecutive intervals. Starting at \(r_0=0\), choose \(r_i\) near \(r_{i-1}+.65B\), within 20, such that the cut is at least six letters from both ends of its long cycle. Put \(A_i=r_i-r_{i-1}\), and let \(b_i\) count the input fragments between those positions. Require
\[
                          A_i-b_i\equiv q_i-1\bmod 2.         \tag{5}
\]
This is possible since neighboring long-cycle boundaries are at least \(K\ge100\) apart. Within that window two consecutive admissible cuts in the same cycle keep \(b_i\) unchanged and toggle the parity. All \(r_i\) can be fixed independently of the remaining choices of \(v_i\). The long input has ample length since \(kB=o(s)\).

On block \(i\), use these long input fragments and \(M_i-A_i\) input fixed points. These exist in total since the required number is \(v_k-r_k=O_K(B)\), independent of the intermediate cuts. The input cycle count there is \(p_i=M_i-A_i+b_i\), where \(b_i\le A_i/K+2\). For sufficiently large \(s\),
\[
 .30M_i\le p_i\le .42M_i,\qquad b_i\le .03M_i,\qquad
 p_i+q_i\le M_i+1 .
\]
Condition (5) gives the sign for a product which is one \(M_i\)-cycle. Apply the incidence refinement in §3. At each internal cut request that the corresponding input and target fragments in the block intersect. These input fragments have length at least six, and the target fragments for two requests are distinct unless the whole block is in a single target cycle.

Join the two factors simultaneously across every internal cut as in §3. Their product keeps exactly the output lengths \(M_1,\ldots,M_k\). This is true even when one original cycle traverses several cuts, since its previously joined part is always disjoint from the next block and the required intersection remains available. At the outer end only one cut in each factor remains for restoration. The first-block mass is \(W_0=v_k\), and
\[
             D=L-r_k,\qquad r_k=.65kB+O(k).
\]
The \(k\) large parts are recognizable before restoration because the second-block parts are below \(B\). The two choices for the number of fixed points come from (4), since \(D\to\infty\) in this case. This gives the required \(\gg B^{k-1}\) first-block choices.

## 7. The exponent and conclusion

In every construction the count after excluding reserved images and allowing for all restoration losses is at least
\[
                \gg B^{k-1}(s+1)^{-13}p(D).                  \tag{6}
\]
Indeed the multiset count loses at most a constant for order, (4) costs four powers and restoration costs nine. In §5, \(D=L\). When long parts have been shortened in §6, \(L\ge.9s,\ D\ge.89s\) for large \(s\). Hence
\[
  2a(\sqrt L-\sqrt D)
   \le \frac{a r_k}{\sqrt D}
   \le \left(\frac{.56\cdot .65}{\sqrt{.89}}+o(1)\right) k\log s
   < .40 k\log s.
\]
The partition formula gives \(p(D)\gg p(L)s^{-.40k}\) uniformly. This weaker bound also holds when \(D=L\). Thus (6) divided by \(p(L)\) is at least a positive constant times \(s^{(k-1)/2-13-.40k}\), exceeding \((s+1)^{K+4}\) for all sufficiently large \(s\). This proves (3). Its bounded-\(s\) argument applies to the finitely many smaller supports by increasing \(n_0\) once. The argument of §2 now proves the theorem.

The proof is asymptotic. The partition estimates and the powers of \(s\) are used only after \(K\) and \(k\) have been fixed. No uniformity in those constants, effective numerical starting degree, or result about the intermediate missing degrees is asserted. See [the local verifier](check_large_alt.py) and [the Lean reductions](LargeAlternating.lean) for checks on individual parts of the argument. Neither verifies the full paper proof.
