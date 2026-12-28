# Referee report on the hexagonal identifying-code certificate

**Recommendation — VERIFIED_AFTER_FIXES.** I find the claimed value **\(53/126\)** established by a computer-assisted proof for the supplied Lean specification. A periodic code attains it. The verified lower estimate holds even for the lower limit of the square densities. I found no loss of legal configurations, unpaid charges, or missing symmetry multiplicities in the main argument. The two minor repairs concern an auxiliary period-index argument and a compiler warning. Neither changes the numerical proof.

**Scope of the verdict.** This is an audit of the mathematical argument, finite certificates and implementations. The two numerical inequalities on local words and the identification of their geometric inputs with the algebraic lemmas remain external to Lean. All three requested Lean runs passed. There is no kernel-checked proof of the complete value theorem here. I make no priority claim.

## 1. What was actually compared

I treated the checkout's [specification](../../datasets/formal-conjectures/FormalConjectures/Arxiv/2610.32192/HexagonalIdentifyingCodes.lean) as authoritative. Its SHA-256 is `3eb3c3de2d44d920efb3d3d31c5f641266ec107c05bcda7b4c118d502707ca1f`. The candidate's `original.lean` differs only by line endings. The block on official lines 45–62 from `def hexGrid` through the density's `atTop`, including the four declarations, agrees literally after newline normalization with lines 46–63 of [UpperBound.lean](patched/UpperBound.lean) and [PeriodicReduction.lean](patched/PeriodicReduction.lean). Both use the specified set of reals under `sInf`. The open question's `answer` and theorem placeholders are absent from the proofs. The official source was left intact.

In the installed Mathlib, `SimpleGraph.fromRel` has adjacency \(p\ne q\land(r(p,q)\lor r(q,p))\) and `neighborSet` is exactly the set of adjacent vertices (`Combinatorics/SimpleGraph/Basic.lean`, lines 135–141 and 448). Thus
\[
 N[(i,j)]=\{(i,j),(i-1,j),(i+1,j),(i,j+(-1)^{i+j})\}.
\]
Moving up from even parity and moving down from odd parity describe the same undirected vertical edges, including at negative coordinates. The predicate requires nonempty traces and equality of traces only for equal centers. The density is the limsup of the **vertex** counts in the inclusive square divided by \((2n+1)^2\).

### The upper code

[Independent Python audit](independent_audit.py) constructs the symmetric closure of the defining relation, then computes each trace as a set of actual integer points. It uses the mask \(26973497722367974736872614604099959047\) at bit
\[
 (-6i-4j+((i+j)\bmod 2))\bmod126 .
\]
All 65,536 centers in \([-128,127]^2\) have nonempty and pairwise distinct traces. A dictionary keyed by the **whole** trace checks distinctness. No neighbor is wrapped before comparing sets. Equal nonempty traces would share a codeword, so the centers would differ by at most two in each coordinate. Translating the first center into \([-126,125]^2\) places the second in the checked halo. Both coordinate periods 252 preserve adjacency and the mask. This proves the infinite assertion.

The inner square contains 26,712 selected sites out of 63,504. All 126 phases occur exactly 504 times, 53 of them marked. Tiling larger squares leaves \(O(n)\) sites uncovered at their boundaries. Hence the ordinary limit, and in particular the upper density, is exactly \(53/126\). The Lean upper estimate alone is one-sided.

### The finite-patch trap

For distinct \(u,v\), separation is equivalent to hitting \(N[u]\mathbin{\triangle}N[v]\). Once domination holds, a pair with disjoint neighborhoods cannot have equal traces. For each patch I first selected centers with **all four** neighborhood sites inside, then formed unordered pairs of such centers with intersecting neighborhoods.

| Patch | Full domination rows | Full-union separation rows | Distinct total | Outside-dependent rows |
|---|---:|---:|---:|---:|
| [24 sites](independent/rows24.json) | 12 | 30 | 42 | 0 |
| [54 sites](independent/rows54.json) | 36 | 120 | 156 | 0 |

The linked files specify the sites and a center or pair witnessing every mask. I also searched a three-site halo for pairs whose difference is contained but whose union escapes. There are none here. This halo suffices because one center must neighbor a point of a nonempty row and the other must be within distance two of that center. The exact sorted lists agree with the arrays used by the Python face computation and the C++ input. Every translated 24-site row induced in a 54-site word is among its 156 rows.

`brick.py` lines 8–18 actually test containment of the entire **difference**. This is mathematically sufficient even on other shapes where a common external neighbor exists. Such a neighbor is present in both traces or neither. Truncating a difference that has an external point would be unsound. No such truncation occurs. In the raw-word search a constraint is evaluated only after its entire support is fixed. Trying a partial word against a row with unassigned possible witnesses would be a different operation.

I tested the erroneous truncated version against the attaining code itself. On \(Q\), centers \((0,-1),(1,-1)\) have the same visible trace \(\{(1,-1)\}\), but only the former sees the codeword \((0,-2)\). On \(G\), centers \((-4,0),(-4,1)\) have the same visible trace \(\{(-4,1)\}\), but only the former sees \((-5,0)\). A truncated checker rejects both legal words. The actual masks accept them. [Reproduction](boundary_examples.py) · [Witnesses](logs/boundary_examples.log).

## 2. Conservation of the first score

Write \(\Lambda=\{(a,b):a+b\ \text{even}\}\). Translates of the six-cycle \(F\) by \(\Lambda\) give the faces. In an even square period of side \(m\), there are \(M=m^2/2\) faces. Every vertex is incident to three faces. Local words are read on the infinite graph. Coincident residues in a small period retain all of their incidences.

I generated face origins in axial coordinates \((a,b)\mapsto(2a+b,b)\). Rotation of an origin acts by \((a,b)\mapsto(-b,a+b)\), together with advancing one corner on the reference face. Reflection sends corner \(k\) to \(2-k\bmod6\). This construction recovers all supplied permutations without using the submitted embedding algorithm. I checked the closed-neighborhood action, recentering by each of the six shifts, both colors, all side directions, and eastward normalization under all twelve symmetries. A rotation through one sixth-turn swaps the colors, while the reflection \(x\mapsto2-x\) preserves them. A reflected side reverses the flank order.

For each corner \(k\) I generated its three incident faces using corner indices \(k,k+2,k+4\) modulo six, and constructed all ordered lookup lists. I compared the coefficient-and-list multisets, including the mirrored terms, against the observed face computation. The following cancellations hold for every marking on a period, independent of extendibility or optimization.

* At a vertex each incident ordered 13-site rule occurs with total coefficient \(2-1-1=0\). Mirror order is treated separately.
* On the 16-site overlap the half-turn followed by displacement \((-1,-1)\) sends \((x,y)\) to \((1-x,-y)\). The two 16-bit table entries sum to zero for **all 65,536 keys**, including defaults.
* For the 42-site horizontal key the edge reversal sends \((x,y)\) to \((4-x,1-y)\). The \(x\)-reflection negates the price and the \(y\)-reflection keeps it. The 20,722 records expand consistently to 82,838 keys, of which 41,419 are negative. The size distribution is 25 orbits of size two and 20,697 of size four. The six rotated words read the six **inverse**-rotated site lists.

Grouping ordered lists by relative coordinates and the first point's color yields 12, 6 and 3 classes respectively, each with zero coefficient after sign transport. The seven translated copies also cancel when expanded separately. The selected terms occur 42 times on each color after reflection and pooling. If \(d_0,d_1\) are fractions within colors, only \(d_0+d_1=2d\) is used. With \(g=3\cdot66220\cdot55\) and \(c=-3(6\cdot66220\cdot23+9240)\),
\[
 \operatorname{mean} S=42g(d_0+d_1)+14c
 =917809200d-384199200=917809200(d-18/43).
\]
This accounts for the incidence, reflection and seven-face factors without assigning equal weights to distinct dihedral orbits. The [incidence test](incidence_audit.py) checks a more specific point needed in the algebraic formalization. The other two incidences at \((x,k)\) are \((x+F_k-F_{k\pm2},k\pm2)\). These two permutations are inverses. Pair the forward and reflected vertex lists at the same actual corner. For the side \(j\), use \(R^{j-4}J\) and \(M R^{3-j-4}J\) for the two edge lists, where \(J=Q\cap(Q+(-1,-1))\). Both use exactly the same physical reversal as the first price. The test compares all 48 signed ordered terms and checks the reversal on coordinates before any reduction modulo a period. It also checks the incidence permutations after projection to sides 6, 8, 10, 12 and 42. [Transcript](logs/incidences.log).

The identities are in [checks.json](independent/checks.json) and the [separate submitted mean replay](logs/audit_mean.log).

## 3. Exhaustion of low words

Let \(L=1381796\), \(T=6750000\), \(\Delta=T-L=5368204\), and \(e=S-L\). Use \(B_0\) for the sum before adding the six first-layer prices.

1. **Raw sublevel set.** For a legal central face each neighbor has 16 prescribed bits. Its least energy over legal completions is a lower bound even if different neighbors minimize incompatibly. The sum with the central energy is therefore a necessary cutoff test. Each added excess above that minimum is nonnegative. The sorted break, intersection consistency checks and newly completed row checks preserve every solution of \(B_0<T\). Center minimization and then minimization under its stabilizer preserve at least one member of each orbit. Generator invariance was checked on the entire \(2^{24}\)-word energy array, including the illegal sentinel.
2. **Negative correction.** Any negative incidence can be rotated to the horizontal one. All negative oriented keys are represented, and the 12 complementary bits are free. Every word outside the two enumerations has \(B_0\ge T\) and all corrections nonnegative. In particular it cannot be low after correction.
3. **A different enumeration.** [independent_core.cpp](independent_core.cpp) reconstructs the energy table from the strict rows and numerical lookup data. Its raw search treats the 30 new sites as six three-bit seams and six private pairs. For each of eight initial seam states it computes the cheapest suffix returning to that state, then lists all sufficiently cheap cycles. It tests the 156 rows only on completed words. The negative case visits subsets of the free sites in descending order. The supplied bank enters only at the final comparison.

| Check | Reproduced value |
|---|---:|
| Legal 24-site words | 5,777,479 |
| Legal energy range | −3,495,948 to 76,230,000 |
| Candidate centers / center orbits | 5,833 / 503 |
| Independent cycles before center-stabilizer reduction | 5,240,006 |
| Raw representatives / minimum | 4,808,932 / −4,724,004 |
| Negative-key completions / legal visits | 169,652,224 / 56,630,140 |
| Corrected minima in the two searches | 1,381,796 / 1,381,796 |
| Distinct corrected low orbits | 4,571,712 |

Every low representative and its score agreed after sorting. The independent and submitted energy files also matched byte for byte. The `goal` of 1,381,798 in the first JSON is not its proved floor. Substituting it would be wrong by two. Every substantive calculation uses `floor` = 1,381,796.

### Necessary low-ring test

A neighboring word must agree on 42 bits with the center. Consecutive satellites share 42 sites, of which 37 are in the center. The remaining five have identical physical order at both ends. Off-center overlaps of nonconsecutive satellites are empty. From satellite \(j\), its successor lies in direction \(j+2\), its predecessor in direction \(j+4\), and the center in direction \(j+3\), modulo six.

`rings.cpp` supplies a convenient set of 2,993 primary representatives. Its work limit returns “retain”. I did not assume that its heuristics certify all deletions. `physical.cpp` inserts every oriented projection in the preliminary filters, then tests full keys and cyclic closure. A filter collision can add work only. Independently I stored 2,473,031 distinct west-facing projections exactly, rotated all six queries into that frame, then regenerated matching low satellites and propagated sets of reachable starting seams. The exact prefilter left 3,609 cases versus 3,872 for the hash filter. Both tests found 2,830 supported centers. All belong to the primary set. The 163 extras cause no loss. Thus a low nonprimary center has a high neighbor. The exact theorem does not depend on the radius-ten covering calculation.

I nevertheless [rechecked the later prunings](independent_rings.cpp) using full physical overlaps and exact cyclic closure. Starting from the permitted 2,993-element superset, the next sets have 508, 236, 135, 85, 55, 28, 16, 10, 3 and 0 representatives. Every surviving representative belongs to the corresponding submitted set. One extra case survives in the submitted depth-two list of 509. This is safe. Inductively a center with a wholly low ball of radius \(j\) must have a closed ring of neighbors surviving depth \(j-1\).

For a possible exceptional high position \(h\) in the radius-ten ball, a position \(p\) has guaranteed low depth at least \(\min(10-\|p\|,\|p-h\|-1)\) in the face metric. Propagating exact overlap support can only remove a word lacking a possible neighbor. Each of **all 331 positions** for \(h\) led to an empty domain, with no quotient by symmetry. This also rules out a wholly low ball. Counting incidences with ball centers on a period yields the intermediate frequency bound \(2/331\). [Independent covering test](logs/independent_rings.log).

[Independent first-layer log](logs/independent_core.log) · [Principal reconstruction](logs/fast_main.log) · [Direct reconstruction](logs/direct_main.log)

## 4. Can the second layer spend money twice?

Set \(t=481604\), \(b=6t=2889624\). A high face has \(e\ge\Delta\). Put \(h(y)=e_y-t\) for high \(y\) and zero otherwise. Write \(A\) for the active faces, the union of the primary and special orbits. There are 1,234 additional orbits, 333 high. The expanded active set has 50,196 words. Exactly 88 orbits have size six and 4,139 have size twelve. I checked disjointness, legitimacy, minimal representatives and recomputed scores. Every primary is low.

For each face, the first outgoing amount is \(6h(y)\). An initially high face has exactly \(6t\) of its own \(6e_y\) left after making **all six** grants. Its next available surplus is only the sum of incoming high grants. In general, before the second payment the surplus over \(b\) is
\[
 U_y=6(e_y-h(y)-t)+\sum_{z\sim y}h(z).
\]
An inactive low face has a high neighbor. Its surplus is at least \(6e_y+\Delta-7t=6e_y+1996976\). Every inactive high surplus is nonnegative as well. For a low payer with any primary neighbors the recipient directions are precisely those neighbors. Otherwise they are all active neighbors. With \(k>0\) directions each gets \(\lfloor U_y/k\rfloor\), totaling at most \(U_y\). With none, there is no payment. This is a simultaneous rule with one budget per payer. All incoming shares go to active faces, so the rule cannot spend another share before it arrives. High active faces do not make this second distribution.

For a primary recipient of a low payer the geometric projection count \(m_y\) bounds the number of actual primary directions above. A high neighbor excludes at least one direction, so \(1\le k\le\min(5,m_y)\). Dividing the nonnegative lower bound on \(U_y\) by this **upper** bound on the denominator is safe. For a special recipient of a low payer the coarse share is zero. For a high payer the coarse amount is its grant alone. The refined amount **replaces** the coarse combined amount. It never supplements it by a second grant.

### Edge orientations

Directed incidences are \((x,j)\), with involution \((x,j)\mapsto(x+d_j,j+3)\). This counts six directions even if a finite quotient repeats a face. Both unsigned flows conserve the total. For the signed current the data are the two endpoint words and the clockwise and counterclockwise flank labels, using zero only for inactive faces. The four patches cover exactly the 80 common sites of the two 96-site patches.

After rotating the observed direction east, the residual reflection is \(Y(x,y)=(x,1-y)\) and it interchanges the flanks. Reversing the directed edge is a half-turn \(J(x,y)=(2-x,1-y)\) on recentered words, together with swapping endpoints and swapping flanks. Composing these operations gives the remaining reflected reversal. My check verified the corresponding equalities and negations on the whole expanded support. The operations are bijections, so unlisted zeroes also satisfy them. The 82,286 original rows expand to 329,022 keys, with 61 orbits of size two. A sign-reversing fixed key could have only zero price. None carries a nonzero value. There is **one lookup per directed side**, independent of the size of a key's stabilizer.

An [additional overlap check](audit_contacts.py) compared the prescribed bits on every physical intersection among the nonzero words of each price row. There were 2,488 rows specifying just two endpoints, 24,291 specifying one flank too, and 55,507 specifying both. No fixed sites disagreed. An inactive label imposes no zero-bit assumption on that word. Of the 4,227 active orbits, 3,694 occur in priced tuples. Removing special orbit 5,804,468,802,638,373 in all its orientations left an unregistered label in row 3,025, indexed from zero. This is an additional rejection independent of the expected number of active orbits. [Transcript](logs/contacts.log).

### Conditional completion and outer minimization

An actual active center \(x\) must have final balance at least \(b\) from
\[
 6(e_x-h(x))+\sum_{y\sim x}h(y)
   +\sum_{y\sim x,\ y\notin A}q(y,x)+\sum_j P_j .
\]
For each neighbor, fixing 42 central bits leaves \(2^{12}\) choices. The exact full-union rows are used. For a fixed inactive payer \(y\) at direction \(j\), \(x\) is on side \(h_0=j+3\) about \(y\). Subtracting the offsets gives \(j-1\mapsto h_0+1\) and \(j+1\mapsto h_0-1\) for the two flanks. A recorded active flank is pinned to its word. A zero flank must be inactive. The other three neighbors vary freely subject to local legality and overlaps.

The payer recurrence starts with \(h(x)\) and one recipient. It counts every active neighbor for high payers, only primaries for low payers with primary \(x\), and active neighbors for low payers with special \(x\) until a primary makes the latter ineligible. State seven is that absorbing event. Every actual completion closes the path. The submitted local minimum is initialized at \(10^9\). For an empty feasible set any finite lower estimate is valid, and for a nonempty set this cap can only lower the estimate. For a fixed count the floor of the share is monotone in incoming grants, so the least sum at each state is safe. Allowing different exterior completions for different payers can only decrease the lower estimate for their **actual simultaneous** receipts.

I checked the following implementation points against the code.

| Source and original line range | Completeness or accounting check |
|---|---|
| `diamond.cpp` 27–84, 92–106 | Scores are recomputed. Exact full-word membership selects roles. The twelve free bits are enumerated, with two five-bit projections for cyclic compatibility. The optimizer and its cache below this code are outside the verification path. |
| `check_rebate.cpp` 14–145 | The price action, key sign, count state and formula agree with the budget. The seven-free-bit loop fixes \(42+42-37=47\) sites. Named flanks are legal active words. Dominated inactive transitions retain the count and can only add a nonnegative grant. The cache checks the full word. |
| `check_rebate_full.cpp` 48–99 | The direct version generates all 4,096 slots before requiring the preceding full overlap. It shares the outer proof with the optimized version. |
| `check_rebate.cpp` 160–305 and `check_rebate_full.cpp` 114–259 | The empty active mask is a closed path through all six positions. The other 63 masks enumerate actual active words, including wraparound gaps and length zero. The price of each signed edge is then fixed. Inactive runs use nonnegative estimates. Excluding a path with one term already at the requested cap cannot conceal a cheaper path. Each substitution subtracts the old bound once. Gap caches are cleared per center and indexed by start, length and both endpoints. |
| `verify_rebate.py` 16–106 | Physical order, full seams, both flanks, integer ranges, and coverage of both parity slices were checked. The lower certificate and energy are hash-checked. The program prints the supplied second digest, so I enforced that digest independently. |
| `export_quotes.cpp` 7–29 and `audit_rebate.cpp` 46–130 | Hints have no authority on their own. With \(a=\beta-h(y)>0\) the scalar check requires \(U_y-ak\ge0\) on every closing path and penalizes loss of eligibility by \(10^{11}\). All positive resources are below \(7\cdot10^9\), so a forbidden path cannot pass. For \(a\le0\), share nonnegativity suffices. |
| `audit_rebate.cpp` 133–279 | The reverse-order calculation enumerates reachable label tuples and uses the minimum diagonal cost for cyclic closure, handling the no-anchor case explicitly. An omitted hint leaves the coarse estimate. The fallback all-ones label pair cannot be a real active context. |

The remaining first-layer sources were reviewed at `brick.py` 4–53, `faces.py` 10–54 and 86–113, `audit_mean.py` 12–86, `verify_lower.py` 12–94, `stars.cpp` 28–107, `check_star.cpp` 27–147, `rings.cpp` 29–129 and `physical.cpp` 21–107. The unused CUDA and optimizer paths supply no premise of this proof.

### Replays and a fourth calculation

| Quantity | Optimized | Direct |
|---|---:|---:|
| Active representatives | 4,227 | 4,227 |
| Legal oriented contacts | 22,300,989 | 22,300,989 |
| Compressed rings | 7,918,793 | 7,918,793 |
| Shortest-path iterations | 438,656 | 438,656 |
| Conditional refinements | 334,677 | 334,677 |
| High payers refined | 149,572 | 149,572 |
| Special recipients refined | 52,778 | 52,778 |
| Minimum certified balance | 2,889,624 | 2,889,624 |

The [even](logs/audit_rebate0.log) and [odd](logs/audit_rebate1.log) alternate slices checked 334,677 hints, 328,134 with positive additional demand. They considered 20,609,274 label tuples, of which 6,639,326 required cyclic tests and 2,556,433 closed among those tests. Their minimum was 2,889,624. These counts have different meanings from compressed rings. The submitted algorithms share code, especially in the underlying score and input geometry.

[My second-layer verifier](independent_second.cpp) instead has a vertex at each seam for the two incident labels and the five-bit seam value. Passing a satellite knows both flanks and its own label. Between fixed seams there are at most four private-bit choices for that satellite. Fix a starting seam state and solve the resulting six-layer shortest-path problem, allowing negative signed transitions. If a cheapest cycle falls short, refine its unresolved inactive contributions. A refinement computes two arms of length two about the payer from the fixed recipient, then joins them at the opposite site. It stores minimum funds by count and eligibility, keeping the center's grant and recipient count exactly once. Every real ring induces a cycle and both arms of a valid join. Each refinement raises a lower bound or permanently resolves a previously untested choice. No exported hints or supplied code are used.

[The independent run](logs/independent_second.log) visited all 4,227 representatives and the same 22,300,989 oriented contacts. Its graphs had 860,208 vertices and 11,582,994 arcs in total. It made 199,929 shortest-path passes, resolved 231,109 conditional contributions, and obtained 55,535 finite minima with a fixed starting state. There were 106,879 high-payer refinements and 44,810 involving special recipients. In 3,795 refinements some completion gave priority to a primary and could block the specified recipient. No refinement had an empty completion set. The **minimum was 2,889,624**. The number of refinements depends on which lower bounds suffice to finish a path, so agreement on that count with a different algorithm is unnecessary.

### Integer and implementation limits

The full paired 24-bit expression is bounded in absolute value by \(2(|c|+6g+42\cdot6000000)<2^{30}\). The observed legal maximum of the paired energy is 76,230,000. Seven such maxima plus six absolute first prices are at most 699,672,696, below the illegal sentinel \(10^9\). The largest second absolute price is 48,270,203. The star lower-bound sum, distributions, signed sums and path costs use wide arithmetic where needed. For example \(6(e-t)\) fits 32 bits when evaluated on low faces, but a whole high-payer budget need not. The latter is accumulated in 64 bits. The \(2^{55}\) unreachable value in the submitted paths dominates even the penalty terms with ample headroom. Unsigned multiplication in the hash functions wraps by definition. Lookup collisions are resolved by exact keys or only add candidates. Assertions were enabled throughout.

## 5. Infinite-volume passage

The cleanest route uses no informal boundary cancellation. Repeat the code on \([-n,n]^2\) with side \(m=2n+6\) and mark the five intervening rows and columns. Translation by \(m\) preserves the parity rule. Distinct copies are at least six apart in some coordinate. Any required nonempty row has sup diameter at most four. Either it meets a filled site or it is wholly in one translated box, where the original code hits it. This applies also at \(n=0\). Write \(\lambda=53/126\) and \(N=(2n+1)^2\). Since \(m^2-N=20n+35\), the periodic estimate implies
\[
 |C\cap[-n,n]^2|\ \ge\ \lambda N-(1-\lambda)(20n+35).
\]
Thus the liminf is at least \(\lambda\). Taking the requested limsup cannot weaken this conclusion.

I also checked direct finite-volume leakage. A single face displacement has sup norm at most two. \(G\) has sup radius at most six about its face origin. The signed rule uses only the one-ring words, and a conditional payment reaches at most two rings. The final balance therefore depends on at most the 150 sites of the radius-four face patch, of brick sup radius ten. Grants and shares cross just one edge each. Cancellations of the original \(r,\phi,p\) lists need only bounded even translations (normalize a first site in \(G\) to \((0,0)\) or \((0,1)\)). For \(n\ge10\), every boundary discrepancy lies in a band of at most
\[
 (2n+21)^2-(2n-19)^2=80(2n+1)
\]
sites. A high grant is below \(7\cdot10^8\), a share below \(5\cdot10^9\), and the signed price below \(5\cdot10^7\) in absolute value. There are only finitely many terms per origin. A concrete upper bound on the magnitude of the total error in sixth-units is \(K\,80(2n+1)\), where one may take
\[
 K=6(84g+14\cdot42\cdot6000000+6\cdot27677116)
    +6(700000000+5000000000+48270203).
\]
The first bracket bounds the selected and lookup terms after normalizing each list. The second bounds the crossing directed flows and signed boundary incidences. Thus the error is \(O(n)=o(N)\), even without periodization. Counts of the two vertex colors in the square differ by one.

### Source convention

[Sampaio, Section 2](https://arxiv.org/pdf/2610.32192) uses graph-ball upper densities and an infimum over centers. The formal specification uses squares. These are different definitions. The extremal conclusion also holds in graph balls. On either color the two-step moves to different vertices are the six face translations. In axial coordinates the radius-\(k\) ball for those moves is \(\max(|a|,|b|,|a+b|)\le k\) with \(1+3k(k+1)\) sites. Vertical matching pairs the colors at distance one. Consequently a graph ball has order \(r^2\) and a fixed-width annulus has order at most \(r\), uniformly in the center. Every fixed brick displacement has bounded graph distance. The direct boundary proof now gives the lower estimate in balls. On the attaining pattern the two colors have equal asymptotic weights and translation by \((-1,1)\) adds two to the phase. The same annulus estimate gives equal frequencies within each parity. No pointwise equality of the two density notions for arbitrary markings is required.

## 6. Exact conclusion

On a period with \(M>0\) face origins, all three redistributions conserve the total. All faces finish with at least \(b\) in sixth-units. It follows that
\[
 6M\big(917809200(d-18/43)-1381796\big)\ge 2889624M,
 \qquad
 d\ge\frac{18}{43}+\frac{1381796+481604}{917809200}
 =\frac{53}{126}.
\]
The upper construction and the filled-border inequality give precisely the official infimum. No finite period search, local-to-global extendibility assumption, LP optimality claim, or classification of all minimizers enters this inference. The integer equality shows **zero rational gap**.

## 7. Perturbations and verification evidence

The independent tests bypass digest checks when testing mathematical changes. A change can give a valid weaker certificate. I targeted the exact claimed conclusion and used prices that participate in a tight period.

| Mutation | Observed reason for rejection |
|---|---|
| Increase signed row 1,415 (zero-based) from 5,371,058 by one throughout its orbit | Actual balance 2,889,623 at \((0,0)\) |
| Reverse that price's sign throughout its orbit | Actual balance −7,852,492 at \((0,66)\) |
| Remove the last special representative | Active-orbit inventory fails |
| Omit 24-site mask 141 | Newly admitted word 16,777,074 misses precisely the deleted row |
| Omit 54-site mask 269 | Newly admitted word 18,014,398,509,481,714 misses precisely the deleted row |
| Change 2,889,624 to 2,889,623 | The derived lower bound falls short by \(1/5506855200\) |
| Negate one vertex lookup coefficient | A translation class fails to cancel |
| Clear bit zero of the upper mask | Empty trace at \((-128,-60)\) |

The smaller floor still follows from a proof of the larger one. What fails is its use to derive the advertised **exact equality**. The missing-orbit and omitted-row tests are structural checks, not disproofs of alternative proof strategies. [Python transcript](logs/independent_python.log) and [the compiled inequality checks](logs/stress_verifiers.log) record the outcomes. The latter run the unmodified optimized executable on altered price streams, moving each affected primary representative to the front within its class to avoid a long delay before the witness. Both exited with code 3 through the numerical shortfall branch. The reported totals were 2,889,623 and −1,728,772 respectively. The second differs from the explicit period witness because the program stops at the first failed ring.

I also evaluated actual simultaneous transfers on \(42\times126\) periods, including a strict enlargement and the all-selected set. The base period has 2,646 faces and every final balance equals the target. The enlarged example includes 899 high and 262 low inactive payers and 1,242 share incidences. Grant and share totals conserve separately, and every signed pair cancels. The all-selected period exercises an empty active set. The submitted [40-example test](logs/check_rebate_examples.log), [reference equations](logs/reference_prices.log), [switch check](logs/switches.log), [rigidity enumeration](logs/verify_rigidity.log) and [restricted-star calculation](logs/verify_star13.log) are supplementary.

### Kernel scope

I used the formal-conjectures checkout as working directory, with the absolute candidate file as the input to `lake env lean -j2`. [Version](logs/lean_version.log) was Lean 4.36.0, release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. There are no occurrences of `sorry`, `admit` or `native_decide` in the three audited sources. All eleven `#print axioms` checks returned exactly `[propext, Classical.choice, Quot.sound]`.

| File and transcript | Exit | Verified scope |
|---|---:|---|
| [UpperBound](logs/UpperBound.log) | 0 | `periodic_identifying` and `upper_bound`. The finite reductions use `decide +kernel`. |
| [PeriodicReduction](logs/PeriodicReduction.log) | 0 | `patch_identifying`, `finite_lower_transfer`, `upper_cell` and `periodic_reduction`. |
| [ChargeAccounting](logs/ChargeAccounting.log) | 0 | `share_bound`, `inactive_balance`, `first_mean`, `total_excess` and `mean_to_fraction`. |

The last file assumes the incidence identities, reversal symmetries, nonnegative local excesses, high-neighbor condition and active inequalities where used. Its proofs establish their algebraic consequences. The two geometry files separately declare the problem definitions. A combined module must share those declarations. An unqualified claim that the complete theorem passed Lean would be false.

I combined the three modules under a single copy of the official definitions in [AuditBridge.lean](AuditBridge.lean). Two additional results passed the same kernel check, bringing the combined module to thirteen printed axiom lists. [Kernel transcript](logs/AuditBridge.log) · [Source generator](build_bridge.py).

* `PeriodicBound.exact_witness_density` proves **unconditionally** that `upperDensity periodicCode = 53 / 126`. It applies the packing injection to the complement and counts the 73 missing residues. Subtracting this upper estimate from the box cardinality gives the required lower estimate for the witness.
* `Audit.value_of_finite_ledgers` proves the exact official `sInf` equality **conditionally**. For every identifying code with period side \(2n+6\) it requires a ledger on \(2(n+3)^2\) faces satisfying the stated incidence, sign, local floor, high-neighbor and active-balance hypotheses. The lemma connects those inputs to the exact density and supplies no oracle for them.

### Provenance and replay

All 94 original distribution members matched the corresponding candidate files. Only numerical data were read from the nested Tsujimura archive. I pinned the following three SHA-256 values.

| Input | SHA-256 |
|---|---|
| `round3_certificate.json` | `9d37a394910d1799da877e8456b3c9d56f6825599dd5c93e434f157557307d70` |
| `lower_certificate.json` | `a2f7e3b3ff8f73290f1fcc0e0649d7e563a4976536b987166eebb83034cd4002` |
| `Tsujimura.zip` | `8160a801b9216385f4e6b3c442fb70b33214f4bc23509b46710c8a1f0c016409` |

The exact JSON member `ht-verification/replay/H/certificates/equality/dual18.json` has SHA-256 `6473d24acc3777445c8fbd5b4c1c7f6f8eeac9ee94e8a4531fa0fd2d3d74a0c1`. The independent 67,108,864-byte energy array has SHA-256 `deeb41a567d02c6876719f551f2b60061cd89fdf27ed5b89110479afce312f8d`.

* [Sampaio, arXiv:2610.32192](https://arxiv.org/abs/2610.32192) states the open hexagonal case and the comparison bounds. The square-versus-ball convention is addressed above.
* [Salo and Törmä, Theorem 1.1 and Figure 4](https://arxiv.org/pdf/2303.00557) give the upper construction. I checked the embedded illustration against the mask by reading the three central strips in red, blue, green order, taking the first coordinate down a zigzag and the second toward the left. The map to the candidate is \(v\mapsto R^2v+(-29,29)\). The period vectors \((126,0),(-11,1)\) in this frame go to \((-63,63),(4,-6)\). All 1,050 sampled vertices agreed, including all 126 central ones. [Check](verify_sources.py) · [Result](logs/sources.log).
* [Tsujimura, version 2](https://doi.org/10.5281/zenodo.24136377) supplies the numerical tables. A [fresh download](https://zenodo.org/records/24136377/files/HT_Verification_v2.zip?download=1) agreed byte for byte with the 5,448,910-byte archive. [Download record](logs/Tsujimura.zip.json). No claimed prior lower bound is needed.
* [Bakhodirkhodzhaev's manuscript, Section 6](https://github.com/TimurAutomation/identifying-codes-archimedean/blob/49bbd2e1aa2cefa666ac25c2f855e751442cca13/Article.en.tex) and [supplement](https://github.com/TimurAutomation/identifying-codes-archimedean/blob/49bbd2e1aa2cefa666ac25c2f855e751442cca13/supplement/hexagonal/README.md) support the attribution of pooled charges and overlap corrections. The cited work leaves the unrestricted equality open. Its results are not assumed.

### Repairs and rerun

The [standalone copy](patched/PATCH_NOTES.md) preserves the numerical inputs and Lean files. The [revised appendix](patched/switch_rigidity.md) makes the period-index inference without applying a decoded face label to a translation that might interchange the two colors. For any rank-two period lattice \(P\), the subgroup \(P\cap\Lambda\) preserves those labels and has index divisible by 63 in \(\Lambda\). Now
\[
 [\mathbb Z^2:P]\,[P:P\cap\Lambda]=2[\Lambda:P\cap\Lambda],
 \qquad [P:P\cap\Lambda]\in\{1,2\}.
\]
Coprimality proves the assertion. This omission concerns only an ancillary rigidity statement.

The original exporter renames `main` to `primary_checker_main`. An ordinary C++ function lacks the implicit success return special to `main`. MSVC emitted [C4715](logs/fast_build_export_quotes.log). The exporter never calls that renamed entry point. I supplied the explicit `return 0` at the successful end of [check_rebate.cpp](patched/check_rebate.cpp). There is no change to a loop, predicate, price, cutoff or failure path. The [revised main text](patched/solution.md) adds the boundary and density-convention explanations. [Manifest](patched/SHA256.json).

The patched replay used a fresh source-only staging directory with no executable, score table, generated masks, core list, saved bank or quote stream. [Exporter build](logs/patched_replay_build_export_quotes.log) · [Full replay](logs/patched_full.log) · [Patched rigidity](logs/patched_verify_rigidity.log) · [Patched star check](logs/patched_verify_star13.log). The rerun exited successfully with the same two floors, all contact and refinement counts, and zero gap. All nine generated input and intermediate files in the comparison matched both original builds byte for byte. The renamed function compiled without the warning. The Lean sources in the patch retain their kernel-tested hashes.

## 8. How to reproduce the audit

[replay.py](replay.py) records commands, working directories, elapsed times and return codes in [run.jsonl](logs/run.jsonl). It targets the local Python 3.12, NumPy 2.4.6 and MSVC C++20/BMI2 toolchain. OMP, MKL, OpenBLAS, NumExpr and Lean thread settings were capped at two, with process affinity confined to two logical processors. No GPU, LP solver or previously built candidate executable was used. [Fast input manifest](logs/fast_inputs.json) · [Direct input manifest](logs/direct_inputs.json) · [Byte comparisons](logs/matching_outputs.json).

In a new sibling audit directory, copy the audit scripts, the three independent C++ sources and `compile_audit.cmd`. Run `python -B -u replay.py`, then `python -B make_patch.py`, `python -B -u complete_audit.py`, `python -B supplementary.py` and `python -B bridge_check.py` in sequence. For the citation checks with PyMuPDF and network access, run `python -B verify_sources.py --download` and record its standard output as UTF-8 in `logs/sources.log`. Run `python -B check_evidence.py` to compare the recorded outputs, or add `--outputs` with this report and result JSON present to check links, validate the schema and package the evidence. The two existing sibling source and specification directories must retain their names or the paths in the scripts must be adjusted. Existing build directories are deliberately refused.

[observe.py](observe.py) imports the **submitted** code solely to export the arrays being audited. [independent_audit.py](independent_audit.py) imports no submitted modules, reconstructs the expected arrays and tables, and compares them to that observation and the actual verifier input streams. The independent C++ stages use only the independently generated geometry, numerical tables, the proposed primary list and the special-orbit records. The primary list is a choice of recipients, never a trusted assertion of completeness. The low-ring test establishes the requisite coverage independently. Stored candidate logs play no role in acceptance.
