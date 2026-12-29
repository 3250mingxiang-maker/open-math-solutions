# Targets moving at most a third of the letters

**Claim.** For \(n\ge5\), every target class in \(A_n\) with support \(m\le n/3\) has a permutation certificate.

This strengthens [the quarter bound](quarter.md). We use the notation and the constructions in §§1, 2, 5 of [alternating.md](alternating.md). In particular a *demand* is a nontrivial cycle of the target, and we work with products \(x\sigma=y\), seeking \(x,y\) of the same prescribed type. During the construction an odd group of demands is allowed one defect. In \(y\) a designated length \(L\) is shortened to \(L-1\), giving a new fixed point \(v\) which is moved by \(\sigma\), with \(\sigma^{-1}v\) on the shortened cycle. The joining operation of §5 eliminates any two such defects, preserving target type. We may therefore allocate groups of demands of either sign and postpone all joining until the end.

Write \(f,b,t\) for the numbers of ones, twos and threes available in the source. Let \(T\) be the sum of all available lengths at least 3, and \(W=T-3t\).

## 1. Enlarging two demands

Consider a single available length \(L\ge3\). Let the decreasing demands \(k_1,\ldots,k_j\ge2\) satisfy
\[
             S=\sum_{i<j} k_i<L<A=S+k_j,\qquad j\ge2 .
\]
Put \(p=\lceil(A-L)/2\rceil\). We can serve this group by the length \(L\) and \(p\) transpositions, with a defect at \(L\) in the odd case. The two extra letters per transposition will enlarge the first and second demands by one each.

First reduce \(k_1,k_2\) by \(p\). This leaves both positive, since \(p\le\lfloor k_j/2\rfloor\). The new sum is \(L\) or \(L-1\). Allow a fixed point if needed, and remember any reduced lengths 1 as distinguished cycles. The sign is unchanged. If the sign is odd, shorten one even cycle by one more letter, to be restored shortly. Denote the present permutation by \(c_0\) on \(L\) or \(L-1\) letters. It is even.

We need long cycles \(x_0,y_0\) with \(x_0 c_0=y_0\), where \(y_0\) has an arrow from one distinguished cycle of \(c_0\) to the other in a chosen direction. Here the distinguished cycles are the two we will enlarge. If either was the even cycle shortened in the last step, choose it as the destination.

To see the arrow assertion, partition the cycles of \(c_0\) into individual odd cycles and pairs of even cycles. On each block take a solution by long cycles, using the one-black-vertex star argument in §5. This includes blocks of size one. The solutions can be conjugated to give the specified permutation on each block. If the distinguished cycles belong to the same block, a cyclic order on that block necessarily has an arrow between them in each direction. If they are in separate blocks, join the two \(y_0\)-cycles by interchanging the images of one letter in each, choosing the source letter in the first cycle and the new image in the second as required. This left multiplication by a transposition joins the two corresponding \(x_0\)-cycles too, preserving the equation. Join the other blocks in the same way, leaving the chosen arrow intact. The joined block containing that arrow has at least two letters so there is always a different arrow to cut.

In the odd case restore the omitted letter \(v\) by choosing \(w\) in the shortened target cycle and setting
\[
        x=x_0(v\,w),\quad \sigma=(v\,w)c_0,\quad y=y_0
\]
after extending the old permutations by a fixed point. Then \(y\) fixes \(v\), and \(\sigma^{-1}v=c_0^{-1}w\) lies on its long cycle. In the even case use \(x=x_0,\sigma=c_0,y=y_0\).

Write the chosen arrow as \(a\mapsto z\) in \(y\). The two letters are on the two different cycles of \(\sigma\) to be enlarged. In the odd case \(a\ne\sigma^{-1}v\), by the chosen direction. Add two new letters \(u,u'\), extend both \(x,y\) by the transposition \((u\,u')\), and conjugate the extended \(y\) by \((z\,u)\). The resulting target, with the old \(\sigma\) extended by fixed points, is exactly
\[
                    \sigma(a\,u')(z\,u).
\]
This follows by moving the first \((z\,u)\) past the extended \(y\). Thus each desired cycle grows by one letter. The new \(y\) has a transposition \((z\,u')\) across the two cycles, giving an arrow for the next step. In the odd case \(v\) is still fixed by \(y\). Its predecessor under the target is unchanged unless it was \(z\), in which case it is now \(u\), precisely the letter replacing \(z\) in the long cycle of \(y\). It therefore remains on the shortened cycle. On subsequent steps the crossing arrow is on a separate transposition. Repeating \(p\) times proves the assertion.

## 2. A sufficient loop condition

Assume \(f+b>0\). Reserve one fixed point if available and otherwise one transposition. Write \(B=b\) or \(b-1\) respectively for the remaining number of transpositions. A loop exists under the following two inequalities.
\[
                     T\ge m,\qquad T+2B\ge 2m-1.                 \tag{1}
\]
The same allocation works for demands of either total sign if we retain any defects until paired with the other groups.

We first note a fallback procedure. If \(T\ge2m-1\) and the reserve is present, use the original greedy construction of §5 with pairs of 4's treated by the nine-letter product of [quarter.md](quarter.md). Indeed every nonfinal step uses strictly less than twice the assigned mass from \(T\). An unfilled demand can always be reached, since \(2m-1\ge m\). When only lengths 3 remain, a pair of 4's costs 9 and a last single 4 costs one 3 and the reserve. After this there are no more 4's. This proves the fallback assertion, including the one-unit improvement.

For (1) proceed with the longest remaining demand \(k\) and largest available length \(L\ge3\), updating \(m,T,B\) after each placement. A placement using at most the assigned mass from \(T\) and at most twice that mass from \(T+2B\) preserves (1). The reserve remains untouched until the fallback is used.

* If \(L\ge k\), take the longest prefix of demands fitting in \(L\), of sum \(S\). If all demands fit, finish. If \(S=L\), use the star construction and continue. Otherwise append the next demand \(h\), so \(A=S+h>L\). Use §1 when \(p=\lceil(A-L)/2\rceil\le B\). This costs \(L<A\) from \(T\) and at most \(A+1\le 2A\) from \(T+2B\). If \(p>B\), then \(L+2B<S+h\le2S\). Use only the fitting prefix in \(L\). The remaining mass \(T-L\) is at least \(2(m-S)\) by (1) and integrality, so finish by the fallback.
* If \(L<k\), take the shortest decreasing prefix of available lengths at least 3 which reaches \(k\). Exact equality permits the ordinary construction of §5. Otherwise let \(R<k\) be the sum before the last length \(d\). Then \(d\le R\), \(R+d>k\). Take the lengths summing to \(R\) and \(p=\lceil(k-R)/2\rceil\) transpositions if \(p\le B\). They cost \(R<k\) from \(T\) and at most \(k+1\) from \(T+2B\). The local justification is given below. If \(p>B\), then \(2B<k-R\). For \(k=4\) this forces \(B=0\) and the fallback already applies. Otherwise use the full prefix of mass \(R+d\) by §5. Since \(R+d+2B<2k\), the remaining mass \(T-R-d\) is at least \(2(m-k)\). Finish by the fallback.

For the local justification in the second case, write \(s\) for the number of lengths summing to \(R\). Thus \(R\ge3s\), and \(R+2p\) equals \(k\) or \(k+1\). For odd \(k\), \(2(s+p)\le k\), so \(k\ge 2(s+p)+1\) and the padded construction in §2 of alternating.md applies. For even \(k\ge6\), \(R-2s\ge2\). The only possibility for a smaller difference is \(s=1,R=3\), impossible since \(R+d>k\). As \(2(s+p)\) is even, it follows that \(2(s+p)\le k-2\). Shorten one of the lengths at least 3 by one, then use the padded construction for \(k-1\) and restore the defect exactly as in §5. For \(k=4\) use the explicit \(3,2\) product there. This proves (1).

## 3. Application when \(n\ge3m\)

The identity is immediate. For nonempty support \(m\ge3\), if \(f\ge m+2\) or \(b\ge m\), we may use the merge described in §5.1 of alternating.md whenever a type has no loop. Hence assume \(f\le m+1\), \(b\le m-1\).

When \(f+b>0\) and \(T\ge m\), condition (1) holds. Indeed \(T+2B=n-f\ge 2m-1\) when \(f>0\), and \(T+2B=n-2\ge2m-1\) otherwise.

When \(T<m\), we have \(f+2b>2m\), so \(f\ge3\) and \(2b\ge m\). If the number of demands is at most \(f\), use the two-colored paths of [quarter.md](quarter.md). Otherwise choose \(f-1\) demands and discard one even-length demand if needed to obtain even sign. Let the chosen mass be \(a\ge2(f-2)\). The path construction consumes at most \(a/2\) twos and leaves a spare 1. We have
\[
        T\ge m-f+2\ge m-a,\qquad 2b_{\mathrm{remaining}}\ge m-a .
\]
Thus (1) serves the rest.

It remains to treat \(f=b=0\). Any length at least \(m\) gives a loop by packing, so assume all are smaller. Let \(R\) now count the demands of length 4. If \(R=0\), the original greedy construction applies with no possible exception. If \(R>0\) and \(W=0\), then \(t=n/3\ge m\). For a loopless type use a merge with \(d=3\). The output is nonsplit since it contains a part 12.

Suppose \(R>0\) and \(W>0\). Place all 4's first. If \(W\ge7R\), the lengths \(L\ge4\) have at least \(R\) slots in total because \(\lfloor L/4\rfloor\ge L/7\). Fill such lengths in order. Each fully used length costs at most 7 per assigned 4, and the last costs less than \(m\), so the cost is at most \(7R+m\). If \(W<7R\), then \(3t\ge3m-7R\ge5R\). Use three 3's per pair of 4's and, if \(R\) is odd, a single length at least 4 for the last one. This costs at most \(9\lfloor R/2\rfloor+m\). In either case the remaining mass is at least \(2(m-4R)\). There are no further 4's, so the original greedy construction finishes. Pair all odd groups at the end.

We have proved that every genuinely loopless type can use a nonsplit merge with \(d=1,2\) or 3. The packing and increasing-chain arguments in §5.1 give distinct partners with loops. Interchange each such pair and use the other loops. The target is nonsplit, so §1 of alternating.md lifts this to the required permutation of classes.

## Checks

`check_gluing.py` checks the exceptional 4-cycle products, constructs both signs of the two-demand enlargement for all 1,820 possible overflowing prefixes with \(3\le L\le20\), and checks (1) by symmetric-group characters on 47,174 pairs in degrees through 22. For a zero modulo 65,537 it retries modulo 65,521. These finite tests are independent checks of the construction. The argument for arbitrary degree is given above.
