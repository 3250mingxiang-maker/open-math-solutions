# Three families of multipliers in alternating groups

Write \(C\) for the target conjugacy class in \(A_n\), \(n\ge5\), and use the symmetric relation \(X\sim Y\) if \(C\subseteq XY\). A permutation of the class labels along this relation suffices by [the matching reduction](solution.md). Here are three partial results, valid in unbounded degree.

* \(C\) may consist of single odd cycles, with any number of fixed points.
* \(C\) may consist of involutions, with any number of fixed points. This result uses 94 small, explicitly verified permutation products.
* \(C\) may be arbitrary of support \(m\) with \(5m\le n\).

None of these statements asserts a matching for every multiplier in large degree.

## 1. From cycle types to classes

A type is a partition of \(n\) including parts 1. It is even when \(n\) minus the number of parts is even. Exactly the types with distinct odd parts split into two \(A_n\)-classes. This follows by checking whether the centralizer has an odd permutation. An even-length cycle or an exchange of equal odd cycles supplies one. With distinct odd parts only powers of cycles occur.

In \(S_n\), to exhibit a type edge between \(\lambda,\nu\) for target type \(\mu\), it is enough to give permutations \(x,c\) of types \(\lambda,\mu\) such that \(xc\) has type \(\nu\). Indeed \(x^{-1}(xc)=c\) and inversion preserves cycle type. A type loop is an edge with \(\lambda=\nu\). Type edges are symmetric. For a nonsplit target a type loop at a split vertex always gives a permutation of the two halves, since odd conjugation interchanges both halves and preserves the target. An edge between two nonsplit vertices works even if the target splits, by odd conjugation.

One more property is useful for a split target. A type loop at a different split type still gives a permutation of that type's two halves for either choice of target half. By the standard alternating-group character formula (James–Kerber, *The Representation Theory of the Symmetric Group*, Theorem 2.5.13), swapping just the two columns for a split type is a character-table symmetry if one swaps the associated two character rows as well. Indeed only that pair of characters distinguishes the two columns, and the pair agrees everywhere else. The Frobenius class-product formula therefore permits swapping the two halves of the vertex type while leaving the target fixed. First use odd conjugation if needed to reach the specified target half.

## 2. A cycle construction with prescribed lengths

We use a bipartite multigraph with its edges numbered. At each black vertex cyclically order the incident edges, giving a permutation \(a\) on the edge set. The white orders give \(b\). The cycles of \(ab\) correspond to face walks of the oriented rotation system, with every other directed traversal recorded. Indeed, traversing to white, turning there and then returning and turning at black acts as \(ab\) on edges directed from black to white. All graph constructions below allow parallel edges.

**Long-cycle lemma.** Let \(k\) be odd and let \(\lambda,\nu\) be partitions of \(k\) of lengths \(p,q\). If \(p+q\le k+1\) and \(k+1-p-q\) is even, then permutations of these two types can have product a \(k\)-cycle.

Interchange the colors if needed to get \(p\le q\). First prescribe positive black tree degrees bounded by \(\lambda_i\), congruent to them modulo two, and summing to \(p+q-1\). The smallest possible sum is \(p+\#\{i:\lambda_i\text{ even}\}\le2p-1\), since \(k\) is odd. The largest is \(k\), and all intermediate sums of the requisite parity occur. Choose positive white degrees bounded by \(\nu_j\) with the same sum, without parity constraints. Such a bipartite tree exists. For example, repeatedly remove a leaf on one side and decrement a degree greater than one on the other side, reversing this step to construct the tree. If a side is all leaves its size and the sum condition give a star. Otherwise some leaf exists by the total degree.

Any rotations on a tree have one face, as is also seen by peeling leaves. The unused black incidences come in pairs at each vertex. Give them arbitrary unused white incidences in pairs. Inserting the first edge inside the unique face splits it in two. The black endpoint has a corner on each of the resulting faces, so the next edge from the same black vertex can start in the face opposite its white endpoint and join the two faces. These rules follow by cutting the boundary walks at the two chosen corners and reconnecting crosswise. Repeating gives one face with the desired degrees, proving the lemma.

**Version with padding.** Suppose \(a_1,\ldots,a_p\ge2\), their sum is at least \(k\), and \(k\ge2p+1\) is odd. There are two permutations, both of type \((a_1,\ldots,a_p)\), with product one \(k\)-cycle and otherwise fixed points. Corresponding cycles in the two permutations can be made to meet, and each cycle meets the support of the product.

Choose \(2\le h_i\le a_i\) with \(\sum h_i=k\). In the construction with both types \((h_i)\), require a tree edge between black and white vertices of the same index for every \(i\). Here is how to do that. Choose black degrees \(b_i\) as above with sum \(2p-1\). On \(p\) indices take a rooted tree with \(b_i-1\) children at index \(i\). These counts sum to \(p-1\) and any such nonnegative list is realizable by removing a zero count, decrementing a positive count and then attaching the removed leaf. Add the matched edges and, for every parent-child pair, join the black parent to the white child. The white degrees are 1 at the root and 2 elsewhere, within their bounds. This is a tree since contracting the matched edges gives the rooted tree. The case \(p=1\) uses just the matched edge. Complete the rotations as above.

For padding at a common letter \(z\) of two cycles of \(a,b\), insert a new letter just after \(z\) in \(a\) and just before \(z\) in \(b\). Then \(ab\) is unchanged on old letters and fixes the new one, by direct substitution. The two cycles still meet and contain an old moved letter. Do this until the required lengths are attained.

In particular, a collection of parts at least 2, one at least 3, with sum at least an odd \(k\ge3\), can realize a type loop for a \(k\)-cycle. Take the shortest prefix of its decreasing rearrangement with sum at least \(k\). At most \((k-1)/2\) parts are needed because that many, if present, have sum at least \(k\). Apply the padded version there and use mutually inverse permutations on the rest.

## 3. All single odd cycles

Let \(k=2h+1\ge3\) and put \(r(\lambda)=n-\ell(\lambda)\). We first match all even types with \(r<h\). Such a type moves at most \(2r<k\) letters. Restrict attention to \(k\) letters by omitting \(n-k\) fixed points. For \(r=0\) interchange the identity with the specified target class. For \(r>0\), subtract one from each nontrivial part to obtain a partition of \(r\). Add \(2h-2r\) to its largest part, append zeros to length \(r+1\), then add one to each entry. The resulting partition of \(k\) has rank \(2h-r>h\). Restore \(n-k\) ones to obtain the partner.

These partners are distinct, since the output rank recovers \(r\) and the construction reverses. They are even, as \(r\) is even. The two lengths on \(k\) letters sum to \(k+1\), so the long-cycle lemma supplies the edge. Both vertices for \(r>0\) are nonsplit. The input has at least three fixed points. The output either has at least two fixed points or came from the partition \(1^r\) of \(r\), in which case \(r\ge2\) and a part 2 remains. Interchange each such pair.

Every type of rank at least \(h\) has a type loop except possibly the fixed-point-free involution. Indeed, if its support is at most \(k\), work on \(k\) letters as before. The equal lengths now satisfy the long-cycle lemma. If the support is greater than \(k\) and some part is at least 3, use the padded version. For a type consisting entirely of transpositions and fixed points with at least one fixed point, take \(h\) transpositions and one fixed point on \(k\) letters and use the long-cycle lemma, leaving the rest unchanged.

It remains to find a fresh nonsplit partner for \(2^{n/2}\) when \(4\mid n\). Take \(c=(1,\ldots,k)\). The partner will be the type of \(xc\) with \(x\) a perfect pairing. If \(n\ge k+3\), pair \(i\) with \(i+h\) for \(1\le i\le h\), then pair \(k\) with \(k+1\) and pair the remaining letters consecutively. On \(2h\) letters the half-turn times \((1,\ldots,2h)\) acts by addition of \(h+1\) modulo \(2h\). Including \(k,k+1\) inserts two letters in one cycle. There is at most one fixed point, even when \(h=1\), and there is a cycle longer than 2. An untouched transposition ensures nonsplitting.

If \(n=k+1\), then \(h\) is odd and at least 3. Pair the first six letters by \((1,3)(2,5)(4,6)\), put the crossing pairs \((a,a+2)(a+1,a+3)\) on every successive block of four up to \(2h\), and pair \(k,k+1\). The six-letter pairing times \((1,\ldots,6)\) has cycle lengths 4 and 2. Appending each crossing block to the long cycle inserts four letters in one output cycle, and adding \(k,k+1\) inserts two. Thus both resulting cycles have even length and neither is fixed. In both cases the partner moves more than \(k\) letters, so was not used earlier, and differs from the involution type. Interchange the two.

Use loops for the remaining types, applying §1. For a split target there is also its unused half. For \(k\ge7\), [Larsen–Tiep, Theorem 1](https://arxiv.org/pdf/2305.04806) says that the product of any two classes of \(k\)-cycles in \(A_k\) covers every nonidentity element. This gives the needed loop on the other half. If \(n=k+1\), extend by a common fixed letter. The two halves stay distinct, since a conjugator between two elements fixing that same unique letter fixes it. The smaller split cases \(k=5,\ n=5,6\) are directly verified in `structural_check.py`. This proves the claim.

## 4. All involutions

Let the target have \(2k\) transpositions. Call \(k\) its height. Direct sums of permutation products add heights. A **block** below is a multiset of cycle lengths. Its weight is their sum and its parity is the weight minus their number, modulo two. Concatenation of blocks means multiset union.

### 4.1 What the finite certificates prove

A loop certificate at height \(j\) on a block \(t\) gives a permutation \(a\) in consecutive standard cycles of lengths \(t\) and an involution \(p\) moving \(4j\) letters, with \(ap\) of type \(t\). For each length at least 3 it also gives a bijection between the cycles of that length in \(a\) and \(ap\) such that matched cycles share a letter. The checker finds these bijections by exhaustive search. At height zero take \(p=1\).

Each matched pair of cycles may be lengthened by four, independently, either keeping the height or increasing it by one. Insert four new letters \(u_1,u_2,u_3,u_4\) before a shared letter \(z\) in \(a\). Extend \(p\) by fixing them or by \((u_1,u_3)(u_2,u_4)\). In \(ap\) the old arrow into \(z\) becomes a path through all four letters, in order \(1,2,3,4\) or \(1,4,3,2\), respectively. Thus the same two cycles grow, and \(z\) stays common. This proves the rule for any number of extensions.

Write \(E=(1,1,1,5)\), \(P=(1,1,2,4)\), \(B=(3,3,3)\), \(Q=(1,1,7)\). For blocks with at most three ones, at most one two, and all other parts in \(\{3,4,5,6\}\), call a nonempty even block of weight divisible by four an **atom** if it has no nonempty proper even subblock of weight divisible by four. A **remainder** is a nonempty even block with no nonempty even subblock of weight divisible by four. Every even block decomposes by repeatedly removing atoms, leaving at most one remainder. The remainder has weight not divisible by four.

The exact checks in `involution_tiles.py` and `tiles.json` give the following facts.

1. There are 18 atoms and 20 remainders. Enumeration is finite because four equal parts 3 or 5, or two equal parts 4 or 6, already constitute an even block of weight divisible by four.
2. For each atom and remainder of weight \(w\) there is a loop certificate at every height \(0,\ldots,\lfloor w/4\rfloor\), except that the top height is omitted for \(E\) and \(B\). All heights are certified for the additional blocks \((1,1,1,2,5,6),(1,1,1,9),(3,3,7)\). There are also type edges \(E\leftrightarrow P\) and \(B\leftrightarrow Q\) at height two.
3. The following combined blocks can be repartitioned into atoms other than \(E\), the first additional block above if needed, and at most one remainder other than \(B\). They are \(E\) plus any remainder without ones, \(E\) plus any atom without ones but with a two, and \(B\) plus any atom with a one. In each check whole atoms of weight divisible by four are removed before accepting a final remainder. Consequently the sum of the new height capacities is the floor of the total weight divided by four.

The stored witnesses use zero-based letters. The default checker needs no random search. It verifies all permutations, cycle lengths, involution supports, cycle intersections, the finite reduction tests and a test extension. The mathematical extension argument above is what permits arbitrarily many paddings.

### 4.2 Cores with few ones and twos

Fix a weight \(m\) and consider all even types of that weight with at most three ones and at most one two. Put \(s=\lfloor m/4\rfloor\). At any height \(j<s\) take the identity on these types. At height \(s\) apply the following two exchanges wherever applicable, taking the identity elsewhere.

* For \(m\equiv0\bmod4\), a core with three ones, no two, and a part exactly 5 exchanges \(E\) for \(P\). Its image has two ones, one two and a part exactly 4. The reverse operation is uniquely defined on that set.
* For \(m\equiv1\bmod4\), a core with no ones and at least three parts exactly 3 exchanges \(B\) for \(Q\). Its image has two ones and a part exactly 7. The number of twos is unchanged. Again the reverse operation is unique.

For an exchange, the leftover block has weight divisible by four, no ones and at most one two. Reducing long lengths by multiples of four to the range 3 through 6, decomposing into atoms and restoring the lengths gives full-height loops on the leftover block. No atom can be \(E\). Together with the stored exchange this realizes the required edge.

Here is the loop argument for all remaining assignments. Reduce each part at least 3 by multiples of four to the range 3 through 6, remembering the original length. Decompose into atoms and possibly a remainder. If \(E\) occurs and there is a remainder, their union is covered by check 3, since \(E\) used all three ones. If \(E\) occurs without a remainder and a two is present, use check 3 on \(E\) and the atom with the two. Otherwise \(E\) can occur only with three ones and no two. At full height, if the exchange did not apply, its reduced 5 came from a length at least 9. Use the \((1,1,1,9)\) certificate and then pad.

If the remainder is \(B\) and a one occurs, use check 3 with an atom containing a one. If no one occurs and the full-height exchange did not apply, at least one of the reduced 3's in \(B\) came from a length at least 7. Use \((3,3,7)\) and pad. These cases cover all possible exceptions at top height. Below top height, even if one exceptional block remains after the combinations, its certified interval falls short by only one. Each four-letter padding supplies the choice of zero or one extra height. The capacities of all the blocks add with no rounding loss since at most one has weight not divisible by four. Sums of these integer intervals therefore give every required smaller height as well.

### 4.3 Restoring arbitrary numbers of ones and twos

For any even type remove \(i\) copies of \(1^4\) and \(N-i\) copies of \(2^2\), taking as many of each as possible. This leaves a unique core as above, of weight \(m=n-4N\). Allocate \(j=\min(k,\lfloor m/4\rfloor)\) to the core and \(r=k-j\le N\) to the removed blocks. The core permutation preserves its weight and keeps its counts of ones and twos within the prescribed bounds.

For the removed blocks fix \(i\) if \(i<N-r\) and send \(i\) to \(2N-r-i\) otherwise. This is a permutation of \(0,\ldots,N\). In the first case use \(r\) blocks \(2^2\) at height one with output \(2^2\), possible by taking two distinct nonidentity elements of the Klein four group on four letters. Leave the others unchanged. In the second case reserve \(N-r\) blocks of ones. On all \(r\) other blocks interchange \(1^4\) and \(2^2\) by multiplying by the double transposition in that block. The output has the asserted number of blocks of ones.

This gives a type permutation for each \(k\). Every split type is fixed as a type, since it has no spare block, no repeated lengths and at most one fixed point. All types moved by the two exchanges or by the spare-block permutation are nonsplit. Section 1 therefore lifts the permutation to \(A_n\), as desired.

## 5. Arbitrary targets of support at most a fifth of the degree

Let \(\mu\) be the multiset of nontrivial target cycle lengths, \(m=\sum\mu>0\), and \(n\ge5m\). In particular \(C\) is nonsplit. We first give two sufficient conditions for a type loop at a type \(\lambda\).

**Packing condition.** The cycles of \(\mu\) can be allocated to individual parts of \(\lambda\) without their total assigned size exceeding the part size.

**Second condition.** Write \(f,b,t\) for the multiplicities of \(1,2,3\) in \(\lambda\), and \(W\) for the mass in parts at least 4. If \(W+3t\ge2m\), there is a loop unless, for some integer \(r\ge1\),
\[
                f+b<r,\qquad W\le 2(m-4r).
\]
The possible exception comes from allocating 4-cycles when only lengths 3 remain.

Here are details of the common construction. Regard parts of \(\lambda\) as available cycle lengths. Form disjoint groups of two possible kinds.

* A single available length \(L\) takes a collection of target cycles whose lengths sum to at most \(L\).
* Several available lengths, all at least 3, take one target cycle of length \(k\) with their sum at least \(k\). When \(k=4\) and only lengths 3 remain among those lengths, instead use a 3 together with a spare 1 or 2.

The packing condition gives only groups of the first kind. For the second condition work with lengths at least 3 and process the largest remaining available length and largest remaining demand. If the length is at least the demand, place the longest prefix of the decreasing demands that fits in that length. Unless finished, the allocated sum exceeds half the length. Otherwise take the shortest prefix of decreasing lengths whose sum reaches the largest demand. This sum is less than twice that demand. Thus until the last step each group consumes less than twice the allocated mass and enough capacity remains. If the largest length is 3 and the largest demand is 4, let \(r\) be the number of remaining 4's. Use one 3 and a spare 1 or 2 for each. Failure for lack of spares implies the displayed exception, since all lengths at least 4 were consumed before these \(r\) demands. Unused parts can always be left unchanged.

For each group we seek a permutation \(x\) of the given lengths such that \(y=x\sigma\), with \(\sigma\) of the assigned target type, has the same lengths. For an even local target in a single length this follows from the long-cycle lemma applied to the desired local type and a long cycle when the degree is odd. In arbitrary degree the same conclusion follows directly from the tree proof by taking the desired local type for the white degrees and just one black vertex. The tree is a star, and the number of unused black incidences is even precisely by the sign of the target. For a single odd-length target cycle spread across several lengths use the padded construction of §2, restricting to a shortest sufficient prefix. In both applications one can invert one factor to read the result as \(x\sigma=y\).

It remains to join the groups with odd local sign in pairs. First produce, in each such group, \(x,\sigma,y=x\sigma\) where one length \(L\) of \(y\) is shortened to \(L-1\) and there is an extra fixed point \(v\) of \(y\) moved by \(\sigma\). We require \(\sigma^{-1}v\) in that shortened cycle. In a single available length \(L\), shorten one even target cycle by one, keeping a part 1 if necessary. The resulting target \(\sigma'\) on \(L-1\) letters is even, and the preceding star argument supplies \(x',y'=x'\sigma'\) both long cycles. Choose \(w\) in the shortened target cycle.

For an even target length \(k\ge6\) spread across several lengths at least 3, use the shortest sufficient prefix of size \(p\ge2\). We have \(k-1\ge2p+1\). For \(p=2\) this follows from \(k\ge6\), and for \(p\ge3\) from \(k>3(p-1)\) together with evenness (for \(p=3\) the minimum is 8). Shorten any one of the available lengths \(L\) by one. All are still at least 2 and their sum is at least \(k-1\). The padded construction of §2 applied to all \(p\) lengths gives \(x'\sigma'=y'\) for a \((k-1)\)-cycle \(\sigma'\), with the shortened \(x',y'\) cycles meeting and involving moved letters. In detail, if the two factors there are \(a,b\), take \(x'=a^{-1},\,y'=b,\,\sigma'=ab\). Choose \(w\) moved by \(\sigma'\) in the shortened \(x'\)-cycle with \(x'w\) in the shortened \(y'\)-cycle. Start at an intersection and follow \(x'\) backwards. Whenever the predecessor is fixed by \(\sigma'\), it too lies in both cycles. Eventually a moved predecessor occurs. For a single available length the same membership holds automatically for the previously chosen \(w\), whether or not it is fixed.

In each ordinary case, extend \(x',y',\sigma'\) by a fixed point \(v\) and put
\[
              x=x'(v\,w),\qquad \sigma=(v\,w)\sigma',\qquad y=y'.
\]
This restores \(L\) in \(x\), restores the desired target cycle and gives \(\sigma^{-1}v=y'^{-1}x'w\) on the shortened cycle of \(y\).

Here are the two special local products for a 4-cycle, on letters starting at 0. Composition acts right to left.

| Lengths | \(x\) | \(\sigma\) | \(y=x\sigma\) | \(v\) |
|---|---|---|---|---:|
| \(3,1\) | \((0\,1\,2)\) | \((0\,2\,1\,3)\) | \((1\,3)\) | 0 |
| \(3,2\) | \((0\,1\,2)(3\,4)\) | \((0\,1\,3\,4)\) | \((0\,2)(1\,4)\) | 3 |

Both shorten \(L=3\) and have \(\sigma^{-1}v\) on a 2-cycle of \(y\). For the second group in a pair, replace \(x,y\) by \(x^{-1},y^{-1}\) and recompute \(\sigma=x^{-1}y\) in the new notation. Its type is unchanged and now \(\sigma v\) is on the shortened cycle, since the new \(\sigma v\) is the old \(xv\), and the old \(\sigma^{-1}v=y^{-1}xv\) was in that cycle.

For the two groups together let \(u\) be the first fixed point and \(v\) the second, and set \(t_0=(u\,\sigma v)\). Replace the combined target \(\sigma\) by \(t_0\sigma t_0\). Then \(x(t_0\sigma t_0)=y(\sigma^{-1}u\,v)(u\,\sigma v)\). The two transpositions splice one extra fixed point into each shortened cycle, restoring both lengths. Since the total target is even, all odd groups can be paired. This proves the two conditions.

### 5.1 Pairing nonloop types

A type without a loop has at least \(m\) copies of some length \(d\in\{1,2,3\}\). Indeed, if \(W+3t<2m\), then \(f+2b>3m\), so either \(f\ge m\) or \(b\ge m\). Otherwise the displayed exception gives
\[
             3t=n-f-2b-W\ \ge\ 5m-2(r-1)-2(m-4r)
                 =3m+6r+2 .
\]
Choose the least such \(d\). Replace \(m\) parts \(d\) by the parts \(d\mu_i\), obtaining a partner. To realize this edge, let the target act on one marked letter from each of the \(m\) cycles, so it joins them in the indicated groups. The partner has a loop by the packing condition. Both types are nonsplit. For \(d=2\) the new parts are even. For \(d=3\) there are at least two 3's left by the displayed estimate. For \(d=1\), if there is no transposition in the input, the exception is impossible since \(f\ge m\) and \(4r\le m\). Hence there were more than \(3m\) ones and repetitions remain.

The map is injective for fixed \(d\). Suppose an output came from two choices \(d<e\). The input using \(d\) contains the multiset difference \(e\mu\setminus d\mu\), where scaling multiplies each part and subtraction is truncated at zero. This difference accommodates all target cycles under the packing condition. Match equal entries of \(e\mu\) and \(d\mu\) as far as possible, drawing an arrow \(i\to j\) when \(e\mu_i=d\mu_j\) is matched. The original occurrences form disjoint increasing chains, including singletons. Each chain with final value \(a\) has sum strictly less than
\[
              a\sum_{\ell\ge0}(d/e)^\ell = ea/(e-d)\le ea .
\]
The part \(ea\) is available from its last, unmatched scaled entry. This gives a loop to the input using \(d\), a contradiction. Thus interchange the nonloop types with their distinct partners and take loops elsewhere. Split types are handled as in §1.
