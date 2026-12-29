# Targets of order three in every alternating group

**Claim.** In \(A_n\), \(n\ge5\), every class of cycle type \(3^k1^{n-3k}\), \(k\ge1\), has a permutation certificate. Such a target is nonsplit. We use the symmetric class relation and the lifting rules in [alternating.md, §1](alternating.md).

The height of a product in this argument is the number of 3-cycles in the target. Heights add under disjoint union. The weight of a block of cycle lengths is its sum. We use a finite collection of explicit products, verified by [three_tiles.py](three_tiles.py) from [three_tiles.json](three_tiles.json).

## 1. Padding and finite checks

On a block of lengths \(t\), a loop of height \(j\) is given by \(x,c\) with \(x,xc\) both of type \(t\) and \(c\) consisting of \(j\) disjoint 3-cycles, with fixed points allowed. Height zero always works. In the stored loops each cycle of \(x\) of length at least 4 can be matched to a different cycle of \(xc\) of equal length with a common letter \(z\). The verifier checks such a matching.

Insert three new letters \(u_1,u_2,u_3\) just before \(z\) in \(x\). Extend \(c\) by fixing them or by the cycle \((u_1\,u_2\,u_3)\). In \(xc\) the arrow into \(z\) then visits the three new letters in order \(1,2,3\) or \(1,3,2\). Thus both matched cycles grow by three and the height can increase by zero or one. The common letter stays available. This works independently on all the matched pairs.

Consider blocks with at most two ones and two twos, no threes, and other lengths 4, 5, 6. A nonempty block of weight divisible by 3 is an atom if it has no nonempty proper subblock of weight divisible by 3. A nonempty block with no nonempty subblock of weight divisible by 3 is a remainder. There are no parity restrictions in these local tests. The whole permutation will have the input parity.

The verifier enumerates 11 atoms and 10 remainders. The box used is exhaustive because three equal parts of length 4 or 5, or one part of length 6, already have weight divisible by 3. It verifies the following facts by explicit permutations.

* For every atom and every remainder other than \((2,2)\), all heights through the integer part of one third of the weight are possible as loops. This also holds for \((2,2)\) together with any atom containing no 2, and for \((1,2,2,2)\) and \((1,1,2,2,2)\).
* There are height-two loops on \((1,1,1,2,2)\), \((2,2,3)\) and \((2,2,2)\).
* There are type edges from \(2^3\) to \((6)\) at height 1 and from \(2^5\) to \((10)\) at height 3.

The program checks 78 positive-height products in total. It uses consecutive standard cycles for \(x\) and stores \(c\) as a list of images on zero-based letters. Its default run checks the given permutations directly.

## 2. The core

First restrict to even types of weight \(m\) with at most two ones and no threes. Put \(s=\lfloor m/3\rfloor\). Apart from a type consisting entirely of twos, all such types have loops at every height from zero to \(s\).

To see this, set aside as many triples of twos as possible. Reduce lengths at least 4 by multiples of three to 4, 5 or 6, recording how much was removed. Decompose the reduced block by removing atoms until there is at most one remainder. If the remainder is \((2,2)\), some atom must occur unless the original type was all twos. Combine the remainder with any such atom, which necessarily has no 2. The finite checks and padding give all heights up to the total capacity of the remaining block, with no rounding loss because at most one summand has weight not divisible by 3.

Each set-aside triple of twos offers heights 0 and 2. Adding any number of these choices to a full interval \(0,\ldots,h\) with \(h\ge1\) still gives the entire interval up to the sum of the capacities. If \(h=0\) and triples were set aside, the block left over consists of one or two ones, since the all-twos case was excluded. Combine those ones with a triple using the extra checks above. This provides a positive full interval. The empty type needs only height zero.

For the all-twos type \(2^b\) the integer \(b\) is even. For even height \(j\le s\), put \(j/2\) disjoint triples of twos at height 2. For odd \(j\) and \(b\ge4\) use an exchange with one of the other core types as follows.

* If \(j\le 2\lfloor b/3\rfloor\), replace three twos by a 6 at height 1, and take \((j-1)/2\) other triples at height 2. There are enough because \(j\) is odd.
* Otherwise \(b\equiv2\pmod3\) and \(j=2\lfloor b/3\rfloor+1\). Replace five twos by a 10 at height 3 and take \((j-3)/2\) other triples at height 2. Here \(b\ge5\) and \(5+3(j-3)/2=b\).

For fixed weight and height there is at most one all-twos type and its partner is nonsplit and distinct. Interchange the pair, fixing every other type by a loop. This proves the core permutation except for weight 4 at height 1, addressed below.

## 3. Restoring the spare blocks

Remove all \(i\) possible blocks of three ones, and all \(N-i\) cycles of length 3. What remains is the unique core of weight \(m=n-3N\). If \(m\ne4\), use height \(j=\min(k,s)\) in the core and \(r=k-j\le N\) in the spare blocks. If \(m=4\) and \(k\le N\), use \(j=0,r=k\). The core and the spare-block operations are permutations within fixed weight and \(N\).

For the spare blocks, fix \(i\) for \(i<N-r\), and otherwise send it to \(2N-r-i\). In the first case, at least \(r\) cycles of length 3 are available and can keep their type at height one each, by multiplying a 3-cycle by itself. In the second case reserve \(N-r\) blocks of ones and interchange each of the other \(r\) blocks between three ones and a 3-cycle. Both directions are type edges at height one. This realizes the stated reflection.

The only even core of weight 4 is \(2^2\). If \(m=4\) and \(k=N+1\), then \(N\ge1\) since \(n\ge5\). Fix the index \(i=0\), using the height-two loop on \((2,2,3)\) and height-one loops on the other \(N-1\) threes. For \(1\le i\le N\), send \(i\) to \(N+1-i\) by the height-two loop on \((1,1,1,2,2)\) and interchanging all remaining \(N-1\) blocks. This is a permutation of the exceptional family.

## 4. The split inputs

The type permutation constructed above is an involution. Every fixed split type can be lifted by odd conjugation. Exchanges within the core always involve nonsplit types. A split type moved by the spare-block permutation must have \(i=0,N=1\) and own a single 3-cycle. Its partner has three additional fixed points and is nonsplit. The split type also has a type loop by using the same core loop and keeping that 3-cycle a 3-cycle at height one.

Write \(U,V\) for its two halves and \(Y\) for the partner. Odd conjugation gives both \(U\sim Y\) and \(V\sim Y\). The type loop gives either two separate class loops or \(U\sim V\). In the former case interchange \(U,Y\) and fix \(V\). In the latter case use \(U\mapsto V\mapsto Y\mapsto U\). This lifts the entire type permutation and proves the claim.

As a separate check, `structural_check.py` evaluates these assignments and the needed split-class edges by unreduced character sums on 7,256 type–target pairs through degree 20.
