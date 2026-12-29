# A support bound of one quarter

This strengthens §5 of [the alternating group proof](alternating.md). The notation, the two local 4-cycle constructions, and the proof of the packing condition are as there.

**Claim.** For every \(n\ge5\) and even target type with support \(m\le n/4\), there is a permutation certificate on the classes of \(A_n\).

It suffices to consider \(m\ge6\). The identity, an odd cycle, and the double transposition cover all smaller cases. As before, let \(f,b,t\) count parts 1, 2, 3 in the source type, let \(W\) be the sum of the other parts, and let \(T=3t+W\).

## Two additional loop constructions

On nine letters take
\[
 x=(0\,1\,2)(3\,4\,5)(6\,7\,8),\qquad
 \sigma=(5\,8\,4\,2)(3\,0\,6\,7).
\]
Then \(x\sigma=(0\,7\,4)(1\,2\,3)(5\,6\,8)\). Thus two demands of length 4 can be assigned to three parts of length 3. This uses 9 units of capacity for 8 units of demand.

Consequently, if \(T\ge2m\) and \(f+b>0\), the greedy procedure in §5 always works. When the largest remaining length is 3 and the largest remaining demand is 4, handle pairs of 4's by this product. At most one 4 remains, for which we use a 3 and the spare 1 or 2. The invariant that the mass of remaining lengths at least 3 is at least twice the remaining demand holds throughout, up until a final placement which completes all demands. In particular there are enough 3's. An odd local sign from the last 4 is handled by the joining rule of §5.

Another construction uses only ones and twos. A subcollection of the target cycles with total length \(a\), number of cycles \(l\), and even sign can be served by \(l\) ones and \((a-l)/2\) twos. For each cycle of length \(k\), draw a path on \(k\) vertices and color the edges alternately red and blue. Take the products of the red and the blue transpositions as the two factors. Their product is a \(k\)-cycle, since the edges of a tree in any order multiply to a long cycle. This last fact follows by removing a leaf edge, moving it to the end by cyclically permuting the product up to conjugacy, and observing that it inserts the leaf. For even \(k\) there is one more edge of one color than the other. The number of such paths is even, so balance the colors between them. Each factor then has \((a-l)/2\) transpositions and \(l\) fixed letters in total.

## Finding a partner

We show that every source type has a loop or satisfies at least one of
\[
                 f\ge m+2,\qquad b\ge m,\qquad t\ge m+2 .
\]
Assume none of these inequalities holds.

If \(T<2m\), then \(f+2b>2m\). From \(b\le m-1\) and \(f\le m+1\) we obtain \(f\ge3\) and \(2b\ge m\). If there are at most \(f\) demands, the path construction gives a loop. Otherwise take any \(f-1\) demands, deleting one even-length demand if necessary to give the subcollection even sign. Its total size \(a\) is at least \(2(f-2)\). The path construction serves it with at most \(b\) twos, leaving at least one spare 1. Since
\[
       T=n-f-2b\ge 2m-f+2\ge2(m-a),
\]
the improved greedy procedure serves the rest.

If \(T\ge2m\) with \(f+b>0\), we have already finished. Suppose then that \(f=b=0\). We have \(T=n\ge4m\). If \(W=0\), then \(t\ge4m/3\ge m+2\), contrary to the assumption. If any part is at least \(m\), use the packing condition. Thus assume \(W>0\) and all parts are smaller than \(m\).

We need only consider failure of the original greedy procedure. By the exception in §5 this requires \(W\le 2(m-4r)\) for some \(r\ge1\), and hence \(3t\ge2m\). Start over and allocate **all** demands of length 4 first. Write \(R\) for their number. Take three 3's per pair, possible since \(9\lfloor R/2\rfloor\le9m/8<2m\). If \(R\) is odd take any length at least 4 for the last one. This length costs less than \(m\). The remaining mass is at least
\[
              4m-m-9\lfloor R/2\rfloor\ \ge\ 2(m-4R).
\]
Apply the ordinary greedy procedure to the remaining demands. The only exceptional length 4 has been removed. In this application place all groups first and then join the groups of odd sign, including any odd group from the initial step, exactly as in §5. This proves the assertion on loopless types.

Finally for each type without a loop use the first applicable inequality to choose \(d=1,2,3\) respectively. Replace \(m\) copies of \(d\) by the scaled demands \(d\mu_i\). The result is nonsplit, since for odd \(d\) two equal parts remain, and for \(d=2\) it has even parts. It has a loop by packing. The increasing-chain argument in §5.1 proves injectivity across all three choices. Interchange each such pair, take the remaining loops, and lift to classes by §1. This proves the claim.
