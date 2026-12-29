# Alternating groups with support approaching half the degree

**Round 2 theorem (paper argument).** Write \(m\) for the support of an even permutation on \(n\ge5\) letters. Every such target has a class permutation as in [the matching criterion](solution.md) whenever
\[
                              n\ \ge\ 2m+224.                    \tag{1}
\]
Thus the support can reach \(n/2-112\), with no restrictions on the cycle lengths. The earlier \(n\ge3m\) bound remains available when \(m<224\).

Two features of the construction matter. We can partially shorten a group of just one or two demands, use a loop with specified internal arrows, and reinsert all the missing letters afterwards. Also, a demand of length \(k\) can merge just \(k-2\lfloor k/20\rfloor\) twos. This saving is enough to treat the case of few fixed points, where the product of two involutions would impose strong pairing constraints on the demands.

The identity is immediate. For the rest, write the **demands** \(k_i\ge2\) for the nontrivial target cycle lengths, so \(\sum k_i=m\). At a given source type put \(f=\#1,\ b=\#2,\ T=n-f-2b\). We call the parts of length at least 3 the available lengths. In a **type loop** we have \(x\sigma=y\) where \(x,y\) have the given source type and \(\sigma\) has the target type, including any necessary fixed points. We use right-to-left composition. Unused parts can be given identical cycles in \(x,y\).

We use [alternating.md, §§1, 2, 5](alternating.md). In particular each local group of demands of odd sign may carry a defect. One length \(L\) in \(y\) has become \(L-1\) and an extra fixed point \(v\), with \(\sigma v\ne v\) and \(\sigma^{-1}v\) on the shortened cycle. Any two such defects can be removed at the end by the joining rule there. Consequently groups need not separately have even sign. We will explicitly indicate when two involutions are used to serve an already even collection.

## 1. Local products with fixed points

**Overflow from a single length.** Take decreasing demands of sum \(A>L\), with at least two demands. Put \(\delta=A-L\) and assume **only** \(\delta<k_2\) where \(k_2\) is the second largest demand. In particular this holds when all but the last demand have sum \(S<L\). Given \(p,r\ge0\) with \(2p+r=\delta\), the group can be served by \(L\), \(p\) twos and \(r\) ones. We allow the usual defect at \(L\). The case \(2p=\delta+1,\ r=0\) also works by [third.md, §1](third.md) when all but the last demand have sum \(S<L\).

Reduce each of the first two demands by \(p+r\). Both are still positive since \(p+r\le\delta<k_2\). Their reduction preserves the sign and gives total mass \(L-r\). Use the long-cycle construction of [third.md, §1](third.md) on these letters. In detail, if the sign is odd shorten one even demand by one further letter, reserving the removed letter \(v\). For the resulting even permutation \(c_0\), choose long cycles \(x_0,y_0\) with \(x_0c_0=y_0\), and a crossing arrow \(a\mapsto z\) of \(y_0\) from one distinguished cycle to the other. A shortened distinguished cycle is taken as the destination. This works even for cycles reduced to singletons. In the odd case restore \(v\) by taking \(x=x_0(v\,w),\ \sigma=(v\,w)c_0,\ y=y_0\) on the extended set, where \(w\) is in the shortened demand. In either case we now have the desired crossing, with \(a\ne\sigma^{-1}v\) if there is a defect.

Choose a letter \(b_0\) on the destination demand other than \(\sigma^{-1}v\) in the defect case. If this demand contains \(v\), we may take \(b_0=v\). Otherwise the predecessor is outside the destination. The letter \(y(b_0)\) belongs to the long cycle of \(x\). Add two new letters \(u,u'\) as fixed points. Replace
\[
       y\ \longmapsto\ (z\,u)y,\qquad
       x\ \longmapsto\ (y(b_0)\,u')x .
\]
Since \(y(a)=z\) and \(a\ne b_0\), the new target is exactly
\[
                      \sigma(b_0\,u')(a\,u).
\]
Both demands have grown by one. The long cycles in the factors have each grown by one and each factor acquired one fixed point. The crossing is now \(u\mapsto z\), the image of \(b_0\) is unchanged, and the defect conditions persist. Repeat \(r\) times. Then perform \(p\) times the two-transposition operation of [third.md, §1](third.md). For clarity, extend both factors by \((u\,u')\) on fresh letters and conjugate the extended \(y\) by \((z\,u)\). With the current crossing \(a\mapsto z\), the new target is
\[
                       \sigma(a\,u')(z\,u).                    \tag{2}
\]
The new \(y\) has a transposition \((z\,u')\) between the two demands, so the operation can be repeated. A defect predecessor at \(z\) changes to \(u\), which replaces it on the shortened cycle. This proves the assertion.

**A single demand exceeding the largest length.** Take the shortest decreasing prefix of available lengths reaching \(k\), with sum \(R+d>k\), \(d\) the last length. Thus \(R<k\) is the sum of \(s\ge1\) lengths, all at least \(d\). Put \(\delta=k-R\). We may use those \(s\) lengths and \(p\) twos and \(r\) ones whenever \(2p+r=\delta\). The variant \(2p=\delta+1,\ r=0\) is [third.md, §2](third.md).

Indeed \(2(R-s)\ge k-1\). When \(s=1\) use \(k\le2R-1\), and for \(s\ge2\) use \(R-d\ge3(s-1)\ge2s-1\) and \(k<R+d\). For odd \(k\) we obtain \(2(s+p+r)\le k+1\), so the long-cycle lemma on exactly \(k\) letters applies to the two identical partitions. For even \(k\) the even left side \(2(R-s)\) is at least \(k\). Shorten one available length in both partitions by one and apply the lemma on \(k-1\) letters, since \(2(s+p+r)\le k\). The two shortened cycles can be required to meet. In the tree proof one may give this white vertex degree at least two when there are at least two vertices of each color. Its capacity is at least two and the degree sum on that side is \(2(s+p+r)-1\). If the desired black-white edge is absent, cut the first edge on the path from the black vertex to the white, and one off-path edge at the white vertex. Join black to white and join the two displaced neighbors. This is again a tree with the prescribed degrees. With a single vertex of each color the edge is automatic. Now restore the defect by [alternating.md, §5](alternating.md), choosing \(w\) with \(x_0w\) in the intersection. This includes \(k=4\) with \(3+1\).

## 2. Loop criterion with mixed resources

If \(f+b>0,\ T\ge m,\ n\ge2m+2\), a type loop exists. Reserve one fixed point or one transposition. Using \(F,B\) for the remaining ones and twos, maintain
\[
                       T\ge m,\qquad T+F+2B\ge2m.              \tag{3}
\]
At each step take the largest remaining length \(L\) and demand \(k\).

* If \(L\ge k\), pack the longest fitting prefix, of sum \(S\). Finish if all demands fit. When \(S=L\), take the prefix alone and continue. Otherwise append the next demand \(h\) and put \(\delta=S+h-L\). If \(F+2B\ge\delta\), apply §1 to this enlarged group. Use as many twos as possible up to \(\lfloor\delta/2\rfloor\) and fill the difference with ones. If that fails, \(\delta\) is odd, \(F=0\) and \(2B\ge\delta+1\), so use the stated variant. This takes at most the assigned mass from \(T\) and at most that mass plus one from the combined resource. If \(F+2B<\delta\), take only the fitting prefix. Since \(L+F+2B<S+h\le2S\), the remaining \(T\) is at least twice the remaining demand.
* If \(L<k\), use the shortest prefix reaching \(k\). Equality gives the usual product of [alternating.md, §5](alternating.md), since \(k=4\) cannot occur with equality. For an overshoot use the notation \(R,d,\delta\) of §1. When \(F+2B\ge\delta\) use the second construction there, with the same choice of twos and ones. Otherwise \(R+d+F+2B<k+d<2k\). For \(k\ne4\) use the full prefix by the padded construction. The remaining \(T\) again suffices for twice the remaining demand. For \(k=4\) we have \(F+2B=0\), so already \(T\ge2m\).

All steps preserve (3) or reach the fallback \(T\ge2m\) with a reserve. The fallback is [quarter.md](quarter.md), using three 3's per pair of 4's and the reserve for a possible last 4. Pair any defects at the end.

## 3. Marking a demand for later enlargement

Formula (2) works also when \(a,z\) lie in the **same** demand and \(a\ne z\). It then increases its length by two. We require a nonfixed arrow of \(y\) inside the demand, with source different from the predecessor of a defect. The new transposition \((z\,u')\) is internal once again. The argument after (2) keeps the predecessor on the shortened cycle. Distinct demands have disjoint internal arrows, so these enlargements can be made independently, before joining defects.

We need two variants, one with just a few marks and one in which many very short demands are marked.

For the long-cycle construction on a single length, we record a refinement. As before, shorten an even demand by one letter for an odd sign. In the resulting even permutation \(c_0\), work on the blocks given by single odd cycles and pairs of even cycles. On an odd cycle use \(x_0=c_0,\ y_0=c_0^2\). On a pair of even cycles \(A,B\) start with the same formulas. Choose \(a_1,a_2\) in opposite parity positions of \(A\) and \(b_1,b_2\) in opposite parity positions of \(B\). Left multiply both permutations successively by
\[
               (a_1\,b_1),\quad (a_1\,a_2),\quad (b_2\,a_i),
\]
where \(a_i\) after the second step lies in the \(x_0\)-cycle opposite to \(b_2\). Such a choice exists since the second step splits the joined \(x_0\)-cycle, separating \(a_1,a_2\). The three steps in \(y_0\) successively join the four parity cycles, giving a single cycle as required. At most four distinct images have been affected in \(y_0\). Thus in each cycle of \(c_0\) of length at least nine there are at least five internal nonfixed arrows.

If a crossing is requested as in §1, retain one in the chosen direction within a paired block, or first join the two relevant blocks by a swap of images producing that crossing. This costs at most one more internal arrow per cycle. Reserve one remaining internal nonfixed arrow per marked demand, excluding the predecessor of the future defect, which can be specified now by choosing \(w\). Also exclude the source \(z\), the image of the crossing arrow, from this choice. Join all other blocks by swaps of images in both factors, avoiding all reserved arrows and the crossing. There is always an unreserved arrow to cut. A block with marks has at least nine letters per mark, and a block with just the crossing has at least two letters. Restore the defect. During the fixed-point enlargements in §1 only the crossing arrow of the old \(y\) is changed. During the first enlargement by (2), the only old arrows of \(y\) changed start at the current crossing source and at \(z\). Subsequent crossings are on the separate added transposition. If \(z\) was a defect predecessor, the replacement predecessor is a fresh letter. Thus the reserved arrows remain usable whenever every marked cycle retains at least nine letters in \(c_0\). In the overshoot variant \(2p=\delta+1\) of §1 we just use one additional singleton in \(c_0\), as in [third.md](third.md).

**Variant A.** Let the demands have total mass \(M\) with \(j\) of them marked, each marked one of length at least 12. Set aside \(j+1\) parts of length one or two for reserves, and let \(F,B\) count the remaining ones and twos. It suffices that
\[
           T\ge M+20j,\qquad T+F+2B\ge2M+20j.                 \tag{4}
\]
In fact order the demands decreasingly, fixing the tie order. Use the weaker invariant with \(20j\) in both bounds replaced by \(D=20j-10\eta\), where \(\eta=1\) if the first remaining demand is marked and zero otherwise. This \(D\) never increases. It decreases by at least 10 whenever a mark is removed, or when a step exposes a mark at the head after an unmarked demand. With no marks left use §2 with one reserve (its proof needs just (3) after reservation).

* If \(L\ge k\), let \(S\) be the longest fitting prefix sum. If it finishes, use the refinement directly. If \(L=S\), take it and continue. When \(0<L-S<10\) and either of the first two remaining demands is marked, take just the prefix. Its extra cost is absorbed by the decrease of \(D\), since a mark has been removed or exposed. Otherwise append the next demand \(h\) and put \(\delta=S+h-L\). If \(F+2B\ge\delta\), use §1 as in §2. Any marked demand among the first two retains at least \(h-\delta=L-S\ge10\) letters before shortening for a defect. All other marks already have length at least 12. Thus the refinement applies. If \(F+2B<\delta\), take just the prefix with the refinement. The remaining mass in available lengths alone is at least \(2(M-S)+D\) by the inequality in §2.
* If \(L<k\), exact equality of the shortest prefix with \(k\) works as before. For an overshoot use §1 if \(F+2B\ge\delta\). In exact-size products the entire set of letters is the demand. For a mark there is a nonfixed cycle of \(y\) of length at least two even after shortening, so an internal arrow avoiding the forbidden source exists. In the variant using \(k+1\) letters, there is at most one fixed point of \(y\), and the counting argument below suffices.
* If \(L<k\) and \(F+2B<\delta\) in an overshoot, the full prefix costs \(R+d\), leaving at least \(2(M-k)+D\) in available lengths. We have \(k\ge12\) while any mark remains. The padded product on \(R+d\) letters has at least \(2k-R-d\) arrows from the demand to itself, by inclusion-exclusion. Only a defect fixed point and its predecessor can be inadmissible since all available lengths are at least three. For a marked demand we are done if \(2k-R-d\ge3\). In the only other possibility \(R=d=k-1\) use just \(R\) and a reserve part. Section 1 with \(\delta=1\), or its variant with a two, works on at most \(k+1\) letters. This costs one reserve while removing a mark.

All steps preserve the weaker invariant. This proves variant A.

**Variant B.** Suppose all \(\ell\) demands have lengths \(2,3,4\), with arbitrary marks on lengths 3 and 4. It suffices that \(T\ge8\ell\) and there are at least \(\ell\) twos. Use the ordinary greedy allocation of §2 without overflowing a single length, so the mass in available lengths remains at least twice the remaining demand until the last placement. When \(L<k\) we have \(L=3,k=4\). Use a 3 and a 2 for each such 4. In the explicit product
\[
       x=(0\,1\,2)(3\,4),\quad \sigma=(0\,1\,3\,4),\quad
       y=(0\,2)(1\,4)
\]
the defect point is 3, its predecessor is 1 and the internal arrow \(4\mapsto1\) works.

For the demands packed into a single length, the refinement above is easier since there is no crossing to maintain. A 3, including a 4 shortened for a defect, has three internal arrows on its odd block before joining. A 4 paired with another even cycle has at least two, since at most two images on that particular 4 have changed from the initial square. Reserve one per mark, avoiding a defect predecessor, then join the blocks by cutting unreserved arrows. Every marked cycle has at least three letters, so the joins are possible. This proves variant B.

## 4. Sources with \(T<m\)

For the rest of the proof assume (1). Put
\[
                d_k=\lfloor k/20\rfloor,\quad
                D_* = 2\sum_i d_{k_i}.
\]
We can restrict to
\[
                         f\le m+1,\qquad b<m-D_*,             \tag{5}
\]
since the complementary cases have the injective partners of §6. Here we construct loops when \(T<m\).

Two identical demands \(k,k\) can be served using \(k\) twos by taking alternate matchings of a \(2k\)-gon. The product advances two steps in opposite directions on the two parity sets. An even collection of \(j\) demands of mass \(a\) can alternatively use \(j\) ones and \((a-j)/2\) twos by the alternating paths of [quarter.md](quarter.md).

**Case \(2b\ge m\).** Serve all identical pairs by polygons. Let \(u\) demands remain, all distinct and of even total sign. If \(f\ge u\), use paths for all of them. Otherwise select \(f\) of them, dropping one even length if needed to give the selection even sign. Use paths on the selection. The remaining \(\ell\) demands satisfy
\[
                  8\ell+f\le8u+1 .
\]
Indeed at least \(f-1\) demands were selected, and for \(f=0\) the assertion is immediate. Since the \(u\) lengths are distinct,
\[
       8u-2D_*\le\sum_{k=2}^{\infty}\max(0,8-4\lfloor k/20\rfloor)
                  =18\cdot8+20\cdot4=224.
\]
Consequently \(T=n-f-2b\ge224+2D_*+2-f\ge8\ell\).

Shorten each of the remaining demands to 3 for odd length or 4 for even length, leaving 2 unchanged. Mark the shortened demands. If the mass changes from \(M\) to \(M_0\), set aside \((M-M_0)/2\) twos to reverse this shortening. The polygons and paths together used at most \((m-M)/2\) twos. There remain at least \(M_0/2\ge\ell\) more twos. Use variant B and regrow the marked demands by (2).

**Case \(2b<m\).** Put \(t=m-T>0\). By (1) and (5),
\[
                         2b\ge t+223,\qquad f\ge t+225.
\]
Group odd lengths singly and even lengths in pairs, in any order. Every group has even sign. Let \(g\) be the mass of the first group bringing the cumulative mass up to at least \(t\), with \(a<t\) the mass of the preceding groups. Put \(t'=t-a\). If \(g\le t'+222\), serve these groups through this one by paths. They need at most \((a+g)/2\) ones and as many twos, available by the displayed bounds, with at least one fixed point to spare. Now \(T\ge m-a-g\) and the remaining degree \(n-a-g\) is at least \(2(m-a-g)+2\). Apply §2.

Otherwise serve just the preceding groups by paths. Within the group of mass \(g\), remove a total \(e\) letters by steps of two, where \(e\) is the least even integer at least \(t'+60\). Only shorten demands if the result is at least 12. This is possible since full reduction leaves at most 13 letters per demand, at most 26 altogether, and \(g\ge t'+223\). At most two demands are marked. Reserve \(e/2\) twos for regrowth. Together with the paths this costs at most \((a+e)/2\le(t+61)/2\) twos. Set aside three more ones for the reserves of variant A. Any excess reserve can simply be ignored. For the new mass \(M=m-a-e\) we have
\[
              T\ge M+60,\qquad T+F+2B=n-a-e-3\ge2M+221 .
\]
Hence (4) holds. Use variant A, regrow, and join all defects. This completes the proof under (5) with \(T<m\).

## 5. No ones or twos

The following argument needs only \(T=n\ge2m+6\). If a demand 4 never occurs, the usual greedy allocation in [alternating.md, §5](alternating.md) works. It also works with arbitrary demands using just lengths at least 4 of total mass at least \(2m\). Write \(W\) for the mass in such lengths.

Suppose \(W>0\) and some demand is 4. First remove pairs of 4's at a cost of three 3's per pair while possible, by [quarter.md](quarter.md). This preserves \(T\ge2m+6\) in the updated notation. If at most two 3's are left, \(W\ge2m\) suffices. Thus it is enough to handle exactly one remaining 4. Write \(L\) for the largest available length and \(k\) for the largest demand.

If \(L\ge k\), pack the longest fitting decreasing prefix, of sum \(S\). If it contains the 4, proceed with ordinary greedy allocation, since \(L<2S\) unless finished. If it omits the 4 and \(L-S\ge4\), add the 4 to the same group and proceed. Otherwise \(S\ge L-3\). If there is a second length at least 4, take it for the 4. Together the two lengths cost at most \(2L\le2(S+4)\), which suffices.

If \(L\ge k\) and \(L\) is the sole length above 3, one can instead put the 4 into \(L\) first and pack other demands until no more fit. Write \(S'\) for the resulting mass. If this finishes or \(2S'\ge L\), we are done by ordinary greedy allocation. Otherwise the next demand \(h\) exceeds \(L-S'\). Use \(\lceil h/3\rceil\) threes for it. This is possible since
\[
               L+h+2\le2(S'+h)
\]
by \(S'\ge4\) and \(h>L-S'\). The remaining mass therefore still suffices, and no 4 remains.

Now suppose \(L<k\), so \(k>4\). If \(W<k\), the mass of 3's exceeds \(2m+6-k\), so use at most \(k+2\) units of 3's for \(k\) and take \(L\) for the 4. The combined cost is at most \(2(k+4)\). If \(W\ge k\), take the shortest decreasing prefix of lengths at least 4 reaching \(k\), of sum \(R+d\) with last length \(d\) and \(R<k\). If the mass of 3's is at least \(k-R\), use the parts summing to \(R\) and just enough 3's to reach \(k\), at cost at most \(k+2\), leaving \(d\) for the 4. Otherwise take the full prefix. Its saving relative to \(2k\) is at least \(2(k-R)\) since \(d\le R\). This more than compensates for ignoring all 3's, so the remaining lengths at least 4 suffice by themselves. Every single large demand spread across parts here uses a shortest sufficient prefix **of the selected parts**, as required for the padded product. This proves the loop assertion when \(W>0\).

There is at most one remaining type, consisting entirely of 3's, and it need only be treated if 4 is a demand. We give it a nonsplit partner containing a 6, all of whose lengths are divisible by three. For \(k\ge3\) let \(j\) be the smallest integer at least \(k/3\) of the same parity as \(k\). Then \(j\le k\) and \(3j\le2k\), as is checked by residues modulo three or directly for \(k=3,4,5\) and then by adding three to \(k\) and one to \(j\). Take \(j\) triples of \(x\). On each choose one or three marked letters, with \(k\) marked in total. On one marked letter start with a singleton target cycle, and on a fully marked triple use that triple of \(x\) as the target cycle. The local \(y=x\sigma\) is again a triple in both cases. Interchange the images under \(\sigma\) of two marked letters in different blocks. This joins the marked cycles and simultaneously joins the two \(y\)-cycles. Repeat to obtain a \(k\)-cycle and a single \(3j\)-cycle in \(y\). A demand 4 gives a 6. For each pair of 2's use two triples and conjugate \(x\) by a swap of one letter from each triple to obtain \(y\). Then \(x^{-1}y\) is a double transposition. A lone 2 joins two triples to a 6 by one swap. This costs at most \(2m+2\) letters in total. Unused triples stay unchanged. The partner has a loop by the \(W>0\) case.

## 6. Distinct partners and classes

For every genuinely loopless type violating (5), use the first applicable one of two rules.

1. If \(f\ge m+2\), merge \(m\) ones into the demands \(k_i\), leaving at least two ones. The output has a loop by packing.
2. If \(b\ge m-D_*\), replace \(m-D_*\) twos by the lengths
\[
                         R_k=2k-4d_k\qquad(k=k_i).
\]
For an individual \(k\), use \(d_k\) blocks of two transpositions and \(k-4d_k\) blocks of one transposition. In a double block take a 4-cycle as the initial target with \(x\) its square, so \(y\) is also a 4-cycle. In a single block mark one letter as a singleton target cycle, leaving the other letter unmarked and fixed by the target. Join the marked cycles by swapping their images as in §5. This gives one \(k\)-cycle and a single \(R_k\)-cycle in \(y\), as desired. Each \(R_k\ge k\), so the entire output has a loop by packing.

All endpoints are nonsplit, by the repeated ones or even parts. Each rule is injective because it makes a fixed multiset replacement. Suppose the two outputs coincide. The source for the first rule must then contain the multiset difference
\[
                          \{R_{k_i}\}_i\ \setminus\ \{k_i\}_i ,
\]
with multiplicities truncated at zero. Match as many equal occurrences as possible, drawing \(i\to j\) when \(R_{k_i}=k_j\). These are disjoint strictly increasing chains because \(R_k\ge9k/5\). Each chain with final demand \(K\) has a corresponding available part \(R_K\) in the difference.

If the demands of that chain fit into \(R_K\), pack them there. Otherwise let \(p\) be the penultimate demand. The excess \(\delta\) satisfies
\[
       0<\delta\le K+\frac94 p-\frac95 K
               =\frac94 p-\frac45 K <p .
\]
Indeed earlier terms decrease by factors at most \(5/9\), and \(p\le5K/9\) gives the strict last inequality. Thus the generalized overflow construction of §1 serves the chain on \(R_K\) with \(\delta\) fixed points. Summing all such excesses costs at most \(m\) ones, available separately since the difference has only parts at least 4. Pairing defects gives a loop at the source for the first rule, a contradiction.

The exceptional partner of §5 cannot be an image of either rule, since a demand 4 would force a part 4 or \(R_4=8\) in the image. Its input is nonsplit because there are repeated triples. Sections 2, 4 and 5 now account for every type. Interchange the pairs just constructed and take the other type loops. The target is nonsplit by (1), so odd conjugation lifts each split type loop to a permutation of both halves as in [alternating.md, §1](alternating.md). This proves (1).
