# Second referee report on the hexagonal identifying-code problem

**28 December 2026 · Arxiv 2610.32192 · Round 2**

## Decision

**VERIFIED_PUBLISHABLE for the supplied patched computer-assisted proof.** The infimum in the specified brick-wall graph is **\(53/126\)**. The displayed periodic code attains it. In fact every identifying code has lower square density at least this value. I found no mathematical repair needed in this round.

**Scope of the decision.** The formal work proves the upper bound, the periodic reduction, finite accounting identities and a conditional value theorem. The hypothesis supplying a valid ledger for every periodic identifying code is discharged here by geometry, mathematics and external integer computations. An unconditional Lean proof of the value is still absent. The Boolean Lean result in [the decision record](AUDIT_RESULT.json) concerns the requested four files only.

The most serious ways this argument could fail are clipping a hitting row at a boundary, losing an orbit, and spending a donor's budget at several recipients under inconsistent assumptions. I checked each separately. The [audited manuscript](patched/solution.md) and [its file manifest](patched/SHA256.json) are the submitted patched versions. My checks and logs are outside that directory.

## 1. Exact question and an attaining code

The official source is `FormalConjectures/Arxiv/2610.32192/HexagonalIdentifyingCodes.lean` in Formal Conjectures revision `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`. Its SHA-256 is `3eb3c3de2d44d920efb3d3d31c5f641266ec107c05bcda7b4c118d502707ca1f`. The four definitions, including the intervening documentation, are a single identical block after newline normalization in [UpperBound](patched/UpperBound.lean), [PeriodicReduction](patched/PeriodicReduction.lean) and [AuditBridge](AuditBridge.lean). The `sInf` expression agrees literally. [ChargeAccounting](patched/ChargeAccounting.lean) is abstract and does not redeclare the graph. The official file itself leaves the answer and question as placeholders. The bridge specifies the value directly. See [the comparison](logs/geometry.log).

In the local Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `SimpleGraph.fromRel` requires distinct endpoints and either orientation of the given relation. Hence
\[
 N[(i,j)]=\{(i,j),(i-1,j),(i+1,j),(i,j+(-1)^{i+j})\}.
\]
The traces must be nonempty, and equal traces must imply equal centers. The density is the limsup at infinity of the real ratio with numerator the cardinality on the inclusive integer square and denominator \((2n+1)^2\). There is no change of center, boundary weighting or restriction to a sublattice of vertices.

[My standalone test](sanity.py) uses the bit at position \((-6i-4j+((i+j)\bmod2))\bmod126\) of the integer \(26973497722367974736872614604099959047\), numbered from zero. Rectangular periods 42 and 126 preserve parity and phase. There are 42 occurrences of every phase in the rectangle, and 2,226 selected sites among 5,292. Tiling an expanding square leaves \(O(n)\) sites outside complete rectangles. This proves the ordinary limit \(53/126\).

For each representative I checked domination and all nine other possible centers with a common closed-neighborhood point, using actual infinite coordinates even across a seam. A common trace would have a point by domination and hence would be one of those 47,628 comparisons after translating its first center. I also checked injectivity of the 5,292 projected traces. The [results](logs/sanity.log) use only standard Python and the numerical inputs.

The attribution agrees with [Salo and Törmä, Theorem 1.1, Figure 4 and Definition 4.5](https://arxiv.org/pdf/2303.00557v4). I checked the picture independently. Reading the three highlighted strips from top to bottom in red, blue, green order gives 16, 19 and 18 selected disks. For the concatenated index \(i\) starting at zero, the corresponding phase is \(46+2\lfloor i/2\rfloor-3(i\bmod2)\) modulo 126, equivalently \(t(R^2(i,0))+58\). [Two samples per disk](figure_audit.py) agree at [all 126 positions](logs/figure.log). The direct graph test above is sufficient independently of that comparison.

## 2. Local constraints and the infinite-volume limit

For a patch \(A\) one may require a hit on \(N[u]\) if it is contained in \(A\), and a hit on the **whole** \(N[u]\triangle N[v]\) if that difference is contained in \(A\). Points of the common part never separate traces. Disjoint neighborhoods need no separation row after domination.

I generated the symmetrized relation on an enlarged rectangle and inspected every intersecting pair there. Padding each coordinate by three suffices. A nonempty contained difference has a site in one neighborhood, putting that center within one coordinate step of the patch and the other within two further steps. I separately required both whole neighborhoods to fit. For these two patches the tests agree, including every bit position.

| Patch | Domination | Separation of adjacent centers | Separation at distance two | Total | Crossing rows discarded, domination / separation |
|---|---:|---:|---:|---:|---:|
| [24 sites](logs/rows24.json) | 12 | 12 | 18 | 42 | 24 / 174 |
| [54 sites](logs/rows54.json) | 36 | 42 | 78 | 156 | 36 / 264 |

Each linked record gives centers, support and packed mask. [The geometry audit](geometry.py) checked the 156 masks actually delivered to C++, all seven translated restrictions, all twelve isometries and the ordered overlap lists. I used the 42 smaller masks in a new [CPU evaluator](energy_review.cpp). Its full output, including the invalid-word sentinel, is byte-identical to both submitted replays. Thus a silently clipped 24-bit row cannot have removed an additional input. All lookups on a patch are formed before any period identification.

**Filled border.** Every row needed on the plane has graph diameter at most \(1+2+1=4\), hence sup diameter at most four. Copy the square of side \(s=2n+1\) with even periods \(m=s+5=2n+6\), marking every gap. Separate copies differ by at least six in some coordinate. A row touching the gap is hit. A row avoiding it is in one copy, where even translation preserves the row. This covers \(n=0\) as well. For any uniform periodic lower bound \(b\),
\[
 |C\cap[-n,n]^2|\ge b m^2-(m^2-s^2),\qquad
 m^2-s^2=20n+35.
\]
Dividing by \(s^2\) proves the lower bound even for the liminf. A rank-two period lattice contains an even square sublattice of arbitrarily large side, by finiteness of the quotient. There is no upper bound on periods in this argument.

**Direct boundary check.** The largest absolute brick coordinate in the 54-site patch is six. A final balance reads at most two further face steps, each of sup length at most two. Radius ten suffices. The ordered first-layer lists may also be translated to a fixed anchor of the same color within that bound. For \(n\ge10\), a lost term or its translated partner lies in the band between the squares of radii \(n-10\) and \(n+10\), of size
\[
 (2n+21)^2-(2n-19)^2=80(2n+1).
\]
There are finitely many bounded terms per origin. Face-origin counts differ from half the vertex count by at most one, and missing vertex incidences are also confined to the band. The error is \(O(n)\), hence \(o((2n+1)^2)\). The periodic proof has exact cancellation on its cell.

[Sampaio, Section 2](https://arxiv.org/pdf/2610.32192v4) uses an infimum over centers of upper graph-ball densities. The same value follows separately. In the basis \((2,0),(1,1)\) the six nontrivial two-step moves on one color are the signed coordinate moves and \(\pm(1,-1)\). Their length norm is \(\max(|a|,|b|,|a+b|)\), by reducing opposite signs together first. Thus the same-color ball of two-step radius \(k\) has \(1+3k(k+1)\) points. Vertical matching compares the other color at graph radii differing by one. Every fixed-width annulus has \(O(r)\) sites around any center, against \(\Theta(r^2)\) volume. Fixed coordinate displacements have bounded graph distance on each color. The preceding cancellations therefore apply in balls. The attaining code has equal phases within each color by translation by \((-1,1)\), which adds two to the phase, and matching equates the two color frequencies in the limit. No equality of square and ball densities for arbitrary sets is assumed.

## 3. Conservation of the first score

Use the manuscript's cyclic face \(F\), its first and second enlargements \(Q,G\), and directions \(d_j\) numbered from east counterclockwise. Work on an even square period of side \(m\ge6\). There are \(N=m^2/2\) face origins of even coordinate sum. Incidences are indexed by the origin and the side or corner, retaining multiplicity under projection. Each corner parity occurs three times on \(F\), each vertex is incident to three faces, and each of the seven shifts of a face is a permutation of origins.

* **Vertex rule.** Fix a physical vertex and one of its incident faces. The ordered 13-site lookup based on this pair occurs with coefficients \(2,-1,-1\) across the three faces. Reflection gives the same cancellation in the opposite cyclic order. For the abstract ledger, sum the two orientation lookups at a physical incidence and let the two permutations cycle its three incident faces in opposite directions.
* **Sixteen-site rule.** The opposite list is obtained by the half-turn and offset \((-1,-1)\), giving \((x,y)\mapsto(1-x,-y)\) on the base list. The supplied table is odd under the induced permutation on all \(65,536\) words, including the zeros. Rotate the pair to each physical side. The reflected term is assigned to its reflected physical side.
* **Forty-two-site price.** On the east overlap the reverse map is \((x,y)\mapsto(4-x,1-y)\). The two commuting reflections have opposite and equal signs respectively, so reversal negates the price. I found 82,838 distinct nonzero entries after expansion from 20,722 rows. Both signs occur 41,419 times. Missing entries also pair correctly.

As an independent symbolic check, I constructed each rotation from the action on face corners and translates. An ordered list is determined up to even translation by its first parity and successive displacements from the first site. Grouping with a sign change under the two odd permutations gives zero coefficients in **12, 6 and 3** classes respectively. Rotating a word before restriction uses the inverse rotation on its list of read positions. The two dihedral generators preserve the full 24-bit table. Orbit reduction introduces no averaging factor of twelve.

Let \(d_0,d_1\) be the fractions selected on the two colors, \(d=(d_0+d_1)/2\). The mean selected count on one face is \(3(d_0+d_1)=6d\). After the reflected copy and seven translates, the corrected score \(S\) has mean
\[
 7\cdot2\bigl(3\cdot66220(55\cdot6d-6\cdot23)-3\cdot9240\bigr)
 =458904600(d_0+d_1)-384199200
 =917809200(d-18/43).
\]
The factors two and seven come from actual summands. This computation also fixes the normalization when the colors have very different densities.

## 4. Exhaustion of the first layer

Write \(B\) for the sum before the 42-bit correction, \(L=1,381,796\) and \(T=6,750,000\). A word with \(S<T\), in particular a violation of \(S\ge L\), must satisfy \(B<T\) or have a negative price. The cases may overlap. The historical `goal` field 1,381,798 in [the first certificate](patched/lower_certificate.json) is not a proved floor. All calculations use `floor`, two units smaller.

[The submitted search](patched/stars.cpp) minimizes six neighbor energies independently conditional on 16 central bits per neighbor. This can underestimate the cost of a consistent union. Subtracting each minimum leaves nonnegative increments, so discarding a prefix already at the cutoff is safe. It tests all \(2^8\) extensions per side, enforces agreement at shared sites and tests the rows when their last sites become known. The central patch is minimized first, then its stabilizer acts on the completion. [The correction checker](patched/check_star.cpp) validates legality, recomputes raw sums and canonicalizes the full word for the corrected list.

I also implemented a separate count in [cover_review.cpp](cover_review.cpp) without quotienting by symmetries. The seven \(Q\)-copies cover 150 distinct rows. Each remaining row is supported on the center and one consecutive pair of satellites. Outside the center, consecutive satellites share three sites and nonconsecutive satellites are disjoint. For each of the 5,833 surviving oriented center words I formed the two paths of three satellites each. A path records its two three-bit end states, hits on the two remaining junction rows and cost. The join requires equal boundary states, at least one hit per junction and total cost strictly below the cutoff. Every full word has exactly one decomposition. This gives **57,696,228** oriented words. The 4,808,932 recorded representatives have distinct full canonical images, are legal and below threshold, and their independently computed orbit sizes \(12/|\operatorname{Stab}|\) sum to exactly **57,696,228**. This tests completeness even at symmetric words.

For the second case rotate any negative side east. I rechecked each fiber with 64-bit sets of allowed completions, intersecting the row tests before evaluating the scores. No choice of sign of the vertical coordinate is omitted. [Independent results](logs/cover_review.log) and [the principal replay](logs/fast_verify_rebate.log) give

| Quantity | Result |
|---|---:|
| Legal 24-bit words | 5,777,479 |
| Least raw \(B\) | −4,724,004 |
| Negative oriented keys | 41,419 |
| Completions and legal visits | 169,652,224 and 56,630,140 |
| Least corrected \(S\) in the two cases | 1,381,796 in each |
| Distinct corrected low orbits | 4,571,712 |

Each low word encountered must match a recorded canonical word and its score. Conversely the independent pass marks every record it encounters and checks that none is left over. Outside both cases the uncorrected score is at least \(T\) and the correction is nonnegative.

**The high-neighbor implication.** [physical.cpp](patched/physical.cpp) uses actual opposite 42-bit projections of every oriented low word. A set bit in a preliminary filter can add work. A true projection cannot be filtered out, and final comparisons use all bits. For each candidate fix one side, propagate attainable projections through the next five sides and require closure. For consecutive sides \(j,j+1\), the directions viewed from the neighbors are \(j+2,j+5\). An actual all-low ring supplies such a path. Of 3,872 preliminary candidates, 2,830 have support, all in the 2,993 primary orbits. The 163 extras only weaken the implication. The optional deeper pruning, finite-period searches and optimization history are unnecessary.

I separately dispensed with the preliminary filter in [ring_review.cpp](ring_review.cpp). I sorted the exact west projections, rotated a requested side east, and changed the matched words back to their physical frame. Five free bits per junction suffice after imposing the center. A six-fold Boolean matrix product has a nonzero diagonal exactly when some relaxed path closes. There are [2,473,031 distinct west keys, 3,609 exact six-side candidates and 2,830 supported centers](logs/ring_review.log). All 2,830 supported centers were primary. The difference \(3872-3609=263\) is harmless extra work in the preliminary filter.

## 5. Conservation and the inactive-face budget

Put \(e_x=S_x-L\), \(\Delta=T-L=5,368,204\), \(t=481,604\), and \(b=6t=2,889,624\). High means \(e_x\ge\Delta\). The primary orbits are low. The 1,234 additional orbits include 333 high ones. All 4,227 representatives are distinct, minimal in their orbits, legal and correctly scored. I recovered 50,196 distinct oriented active words from them, including every face of the attaining code. See [the separate price and score audit](logs/tables.log).

Each face starts with \(6e_x\). For every incident side let
\[
 h_x=\mathbf 1_{e_x\ge\Delta}(e_x-t), \qquad
 B_x=6e_x-6h_x+\sum_{y\sim x}h_y .
\]
A high face makes six payments of \(e_x-t\). Together they spend \(6(e_x-t)\), leaving **exactly** \(6t\) of its starting charge. An inactive high face can spend only its newly received amount \(\sum h_y\) in the next distribution. A low inactive face has a high neighbor by Section 4. Its surplus obeys
\[
 U_x=B_x-b\ \ge\ 6e_x+\Delta-7t
 =6e_x+1,996,976\ge0 .
\]
These are simultaneous first payments. No receipt is used as a source for another first payment.

For a low inactive face with primary neighbors, use precisely the primary directions. Every other inactive face uses all active directions. Active faces have empty recipient sets. For \(k>0\) recipient directions the **same** \(U_x\) yields \(k\lfloor U_x/k\rfloor\) in total payments, leaving \(b+(U_x\bmod k)\) at the donor. For \(k=0\) the whole surplus remains. No two inactive faces pay one another in this step. A bound used by one recipient cannot authorize a separate disbursement. Each bound is a lower estimate of that recipient's share under the single actual recipient set.

The signed price is defined only between active endpoints. With side \(j\) turned east, the key consists of the center, the neighbor, the clockwise flank and the counterclockwise flank. An inactive flank is the zero label. The seven-word union has 96 sites and adjacent unions share 80, exactly the union at the two endpoints and two common flanks. Reversal interchanges endpoints, interchanges flanks and applies the recentered half-turn to all four words. Reflection in the normalized east axis interchanges flanks and applies \(Y(x,y)=(x,1-y)\). In the four-entry expansion, composing these two operations gives the remaining symmetry. My [table check](tables.py) found no inconsistent nonzero slots in the 82,286 input rows. All 329,022 expanded entries have the required negative under reversal and equality under reflection. The support is closed under both maps, so the default zero also obeys these identities.

On the quotient, \((x,j)\mapsto(x+d_j,j+3\bmod6)\) is an involution on the \(6N\) **incidences**. It pairs every sent grant or share with precisely one receipt and cancels the signed terms. Hence the final balances \(W_x\) satisfy
\[
 \sum_x W_x
 =\sum_x\left(B_x+\sum_{y\sim x}q(y,x)-\sum_{y\sim x}q(x,y)+\sum_j P_j(x)\right)
 =6\sum_x e_x .
\]
This holds even if different local positions coincide modulo a small period. The [additional physical tests](logs/flow_review.log) use the two separate color classes on \(6\times6\), a full \(8\times8\) marking, the witness and four different periodic enlargements. They compare totals after every stage and verify individual remainders, including high inactive donors with multiple recipients. These are tests of the general identity, whose proof is the incidence calculation.

## 6. Why the active tests cover every actual code

I checked [the common routines](patched/diamond.cpp), [the fast checker](patched/check_rebate.cpp), [the direct checker](patched/check_rebate_full.cpp) and [the alternative recurrence](patched/audit_rebate.cpp). The following points are necessary for their use.

1. **Neighbor domain.** Each fixed 54-site word determines 42 bits of each neighbor. The remaining 12 are enumerated before testing the neighbor's own 156 rows. Consecutive neighbors have 42 sites in common, 37 fixed by the center. The other five form a 32-state transition. Translation preserves the order of the extracted bits. I checked both directions at all six positions, including wraparound. Every actual ring closes. Dropping other consistency tests enlarges the domain and can only decrease a minimum.
2. **Coarse costs.** A high neighbor contributes at least its direct grant. For a primary recipient and a low inactive payer \(y\), an actual recipient direction must admit a matching oriented primary projection. If \(m_y\) counts such directions then \(1\le k\le\min(5,m_y)\), since one direction is high and primary words are low. Dividing \(6e_y+\Delta-7t\) by this upper bound and rounding down is safe. At a special recipient the coarse low-payer estimate is zero. Every coarse cost is nonnegative.
3. **Complete outer enumeration.** Test all 64 active-position masks, retaining concrete oriented words at each active position. With these fixed the signed receipts are determined. Inactive runs use minimum costs at their prescribed states. A zero-length run requires identical states. A ring with no active neighbor uses all 32 diagonal entries of the six-step product. The wraparound gap is counted once. A lower estimate is valid without simultaneous realizability of its minimizing completions.
4. **Conditional calculation.** Seen from payer \(y=x+d_j\), the center is in direction \(h=j+3\). Subtraction gives directions \(h+1,h-1\) for the two flanks at \(j-1,j+1\) around \(x\). Each recorded nonzero flank is fixed to its full word. A zero flank is required to be inactive. Initialize with the known grant of \(x\) and count one. Walk the other five positions and require closure. For high \(y\) count active words. For low \(y\) and primary \(x\) count primary words. For low \(y\) and special \(x\), count active words unless a primary appears, in which case \(x\) is excluded and the share is zero. Marker 7 cannot collide with a count from one through six. At fixed step, outgoing key and count, a smaller incoming sum dominates, since the final floor division is monotone. Add the payer's own \(6(e_y-t)\) only when low. The high payer's direct grant occurs once, outside this division.
5. **Pruning and caches.** The direct calculation tries 4,096 words per position. The fast calculation fixes \(42+42-37=47\) sites and tries \(2^7\) choices, or uses a known full flank. A disagreement on the common bits rules out that transition. Skipping an inactive transition already dominated in every count state is justified by nonnegative grants. Saved results identify the center, position, payer and both flank labels as applicable. Gap caches are cleared per center and include start, length and endpoints. Collision handling compares full keys. A nonexistent closing path cannot come from an actual code.
6. **Early termination.** If a gap needs \(a\) units, a path already containing one cost at least \(a\) cannot beat \(a\). The truncated minimum over the remaining paths is a lower bound. Raising estimates on a minimizing path and taking the largest lower bound found preserves validity. Every changed estimate is certified for its own context. When no cost rises, stopping is safe. The reported minimum can therefore be a capped lower bound. It need not be an uncapped minimum over all formal configurations.

The separate recurrence treats the exported suggestions as untrusted. For a claimed combined receipt \(\beta\), put \(a=\beta-h_y\). Nonpositive \(a\) is automatic. For positive \(a\), when \(x\) is a recipient the condition is exactly \(U_y-ak\ge0\). The alternative dynamic program minimizes this single quantity clockwise and charges for the known recipient exactly once. A primary that would exclude a special recipient at a low payer incurs a penalty \(10^{11}\), larger than all the available funds. Thus any such path would fail. The outer test traverses active labels in reverse order and takes the minimum closed cost by a Boolean reachability test followed by a min-plus product. It does not depend on the main gap-refinement decisions.

**Arithmetic safety.** An absolute partial-sum bound for a paired raw face is 690,001,200, below \(2^{30}\). The legal paired range runs from −3,495,948 to 76,230,000. The largest absolute prices in the two stages are 27,677,116 and 48,270,203. The absolute raw-plus-first-price bound \(7\cdot76230000+6\cdot27677116=699672696\) is below the \(10^9\) sentinel. A six-term grant sum plus any low payer's own contribution is below \(7\cdot10^9\). The \(2^{55}\) unreachable marker is well beyond even the six penalties. Bit indices fit the stated unsigned widths, and all larger balances and path sums use signed 64-bit integers. Floor division is used on nonnegative numerators with positive counts.

## 7. Replays and attempts to falsify the claim

I built new executables in two separate source copies. Neither run started with generated scores, masks, word banks, primary lists or quotes. The direct run first completed its own first layer and then reused only those new files. [All 19 compared intermediate files](logs/matching_outputs.json) are byte-identical between runs. The submitted variants share the outer minimizer, so identical logs alone would give weak assurance about it. The alternate recurrence and the independent calculations above address that dependence.

| Check | Fast | Direct |
|---|---:|---:|
| Active centers | 4,227 | 4,227 |
| Legal oriented contacts | 22,300,989 | 22,300,989 |
| Compressed rings | 7,918,793 | 7,918,793 |
| Gap iterations | 438,656 | 438,656 |
| Distinct conditional computations | 334,677 | 334,677 |
| High payers / special recipients refined | 149,572 / 52,778 | 149,572 / 52,778 |
| Certified floor in sixths | 2,889,624 | 2,889,624 |
| Exact lower bound and gap | \(53/126,\ 0\) | \(53/126,\ 0\) |

[Fast log](logs/fast_verify_rebate.log) · [Direct first layer](logs/direct_verify_lower.log) · [Direct second layer](logs/direct_verify_rebate.log) · [Alternate even centers](logs/fast_audit_rebate0.log) · [Alternate odd centers](logs/fast_audit_rebate1.log)

I also [read the exported contexts independently](quote_audit.py), checking the center and payer overlap, both named flank positions and uniqueness within each center. Rescoring 197,874 distinct inactive payer words gave the same direct grants. In [44,438 contexts](logs/quote_contexts.log) both flanks were named. No exported value reached the cap of \(10^9\).

The two alternate passes together checked 334,677 suggestions, including 328,134 positive share demands. Of 20,609,274 label tuples, 6,639,326 required the cyclic test and 2,556,433 of those closed. The minimum over tested closed paths was 2,889,624. The supplementary [40 examples](logs/fast_check_rebate_examples.log) covered 4,989 faces, 3,835 active faces and 19,160 nonzero directed signed receipts. [All 67 compressed reference equations](logs/fast_reference_prices.log) had zero slack.

### Corruptions

I chose a price actually used on a tight period, so changing it tests an inequality even though opposite signs still conserve the total. The following tests bypass digest failures. [Standalone mathematical checks](logs/sanity.log) and [separate executable failures](logs/mutations.log) both rejected all three.

| Change | Reason for rejection |
|---|---|
| `floor6` from 2,889,624 to 2,889,623 | The implied fraction is \(2316375599/5506855200\), short by \(1/5506855200\). The fixed-target alternate verifier also rejects the header. |
| Price at zero-based row 1,415 from 5,371,058 to 5,371,059 | The witness ledger conserves its total but its minimum drops to 2,889,623. The principal executable exits 3 on word `6094354804822202` at this same shortfall. |
| Remove special orbit `5804468802638437`, score 11,806,622 | This high witness orbit cannot be primary. It is missing from the required list and the executable finds a price referring to a missing active word. |

A lower floor alone can be a valid weaker inequality. It fails as a certificate of the specified equality. The principal C++ program by design accepts a parameterized target. The fixed-goal check and exact rational comparison are material. These tests establish rejection of the stated mutations, without claiming every conceivable data change must invalidate a proof.

### Exact conclusion

Every inactive face retains at least \(b\) and the active calculation proves that bound for every active face. Conservation and the first mean give
\[
 6N\bigl(917809200(d-18/43)-1381796\bigr)
 =\sum_x W_x\ \ge\ 2889624N .
\]
Since \(N>0\),
\[
 d\ge \frac{18}{43}+\frac{1381796+2889624/6}{917809200}
   =\frac{18}{43}+\frac{1863400}{917809200}
   =\frac{53}{126}.
\]
The filled-border estimate applies to arbitrary infinite identifying codes. The explicit example attains equality. This proves the exact infimum and shows it is a minimum.

## 8. Kernel audit

I invoked `lake env lean -j2` from the specified Formal Conjectures checkout with absolute input paths. The [version log](logs/version.log) identifies Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. I checked the source for `sorry`, `admit`, `native_decide`, `sorryAx`, new axioms and unsafe declarations. I parsed every printed dependency list, including line wraps. The four inputs are clean. The upper finite checks use `decide +kernel`.

| Input and new log | Exit | Printed lists | Scope |
|---|---:|---:|---|
| [UpperBound.lean](logs/UpperBound.log) | 0 | 2 | Witness identification and infimum upper bound |
| [PeriodicReduction.lean](logs/PeriodicReduction.log) | 0 | 4 | Patching, lower transfer, cell upper estimate and equality of infima |
| [ChargeAccounting.lean](logs/ChargeAccounting.log) | 0 | 5 | Share budget, inactive bound, first mean, total excess and final comparison |
| [AuditBridge.lean](logs/AuditBridge.log) | 0 | 13 | The same eleven, exact witness density and the conditional value theorem |

Every one of the 24 printouts gives exactly `[propext, Classical.choice, Quot.sound]`. There are 13 distinct printed results across the four inputs. The [process records](logs/status_lean.jsonl) give the actual commands and exit codes.

The bridge includes each of the submitted proof bodies verbatim, using one copy of the grid definitions. Its `value_of_finite_ledgers` takes as a premise that for **each** \(n\) and **each** identifying marking repeating with period \(2n+6\), there exists a ledger satisfying its counting, sign, floor, high-neighbor, recipient, support and active-balance fields. The cell has \(2(n+3)^2=(2n+6)^2/2\) faces. Index the origins by those elements, choose the two cyclic permutations at a vertex and the physical side reversal, and use the seven translations as shifts. The incidence and mean calculation in Section 3, the local bounds in Sections 4–6 and the recipient rule supply precisely these fields. The empty-beneficiary condition on active faces concerns the second distribution only. A high active face still makes first payments. The computer-assisted step is the verification of those fields, including the numeric tables, on the mathematical side of the bridge. A clean axiom list does not remove this premise.

## 9. Round 1 changes, provenance and publication

**Period-index repair.** In [the optional appendix](patched/switch_rigidity.md), decoded labels apply to translates in the face lattice \(\Lambda\). For a rank-two period subgroup \(P\), apply the label argument to \(P\cap\Lambda\). The phase homomorphism on \(\Lambda\) is onto \(\mathbb Z/63\) since an increment is 1. Hence \(63\mid[\Lambda:P\cap\Lambda]\). The tower formula
\[
 [\mathbb Z^2:P]\,[P:P\cap\Lambda]=2[\Lambda:P\cap\Lambda]
\]
and \([P:P\cap\Lambda]\in\{1,2\}\) prove the stated divisibility by 63. This reasoning never decodes an odd displacement. [The rigidity replay](logs/fast_verify_rigidity.log) checked all 804 local words, 378 labels and 5,328 directed matches. [The 13-site replay](logs/fast_verify_star13.log) checked 38,260 extensions, 804 zeros and the sharp witness. This does not classify unrestricted minimizers.

**Exporter repair.** [export_quotes.cpp](patched/export_quotes.cpp) renames the included `main` to `primary_checker_main`. That ordinary function now has an explicit success return. The exporter calls `verify` and never calls the renamed entry point. [The fresh build](logs/fast_compile_export_quotes.log) has no C4715. The [even](logs/fast_export_quotes0.log) and [odd](logs/fast_export_quotes1.log) exports succeeded. No proof predicate changes. Neither earlier repair requires a further modification to the copy under review.

**Sources.** The paper version of the problem, with its graph-ball convention, is documented by [Sampaio](https://arxiv.org/abs/2610.32192v4). The upper construction is checked against [Salo and Törmä](https://arxiv.org/abs/2303.00557v4) in Section 1. The two numerical functions come from [Tsujimura's version 2 record](https://doi.org/10.5281/zenodo.24136377) and are described on [the author's page](https://universion-closure-logic.com/research/papers/identifying-code-density-bounds/). A [fresh retrieval](logs/release.log) from the [official file link](https://zenodo.org/records/24136377/files/HT_Verification_v2.zip) matched all 5,448,910 bytes. Only the numerical JSON member is consumed by the proof. [Bakhodirkhodzhaev's Section 6](https://github.com/TimurAutomation/identifying-codes-archimedean/blob/49bbd2e1aa2cefa666ac25c2f855e751442cca13/Article.en.tex) and [the associated supplement](https://github.com/TimurAutomation/identifying-codes-archimedean/blob/49bbd2e1aa2cefa666ac25c2f855e751442cca13/supplement/hexagonal/README.md) support the attribution of pooling and overlap corrections. No external lower-bound theorem, solver optimality or chronological priority is assumed.

**Publication packaging.** The included `ht-verification/RIGHTS.txt` asks for permission to redistribute the verification archive. The historical `hexagonal_progress_v41.zip` also contains a copy. Preserve the private audit copy. For a public supplement, omit both ZIPs unless redistribution is authorized, direct readers to obtain the official numerical archive as `Tsujimura.zip`, and publish a manifest for the released files. The historical ZIP is unnecessary for the proof. This is a packaging note, with no effect on the mathematical verdict. No material was submitted or uploaded.

## 10. Evidence and reproduction

I verified all 95 entries of the original manifest and compared all 96 files, including that manifest, against the Round 1 patched directory. [The complete input and evidence checks](logs/final_checks.json) include the four audited Lean sources. The two proof certificates and the verification archive have the following SHA-256 digests.

| Input or generated table | SHA-256 |
|---|---|
| `Tsujimura.zip` | `8160a801b9216385f4e6b3c442fb70b33214f4bc23509b46710c8a1f0c016409` |
| `dual18.json` inside the archive | `6473d24acc3777445c8fbd5b4c1c7f6f8eeac9ee94e8a4531fa0fd2d3d74a0c1` |
| `lower_certificate.json` | `a2f7e3b3ff8f73290f1fcc0e0649d7e563a4976536b987166eebb83034cd4002` |
| `round3_certificate.json` | `9d37a394910d1799da877e8456b3c9d56f6825599dd5c93e434f157557307d70` |
| `energy.bin` in all three evaluations | `deeb41a567d02c6876719f551f2b60061cd89fdf27ed5b89110479afce312f8d` |

Environment used here was Windows x64, Python 3.12.10, NumPy 2.4.6, MSVC C++20 with assertions and BMI2, and Lean 4.36.0. Computational workers were restricted to two logical CPUs in total. The four requested numerical thread limits were set to two. The independent core scripts use Python's standard library and C++20. Figure inspection alone additionally uses PyMuPDF and Pillow.

* The shortest independent test is `python -B sanity.py`. It needs only the three numerical inputs in `patched`. [The raw mutation harness](mutation_replay.py) additionally needs the fresh fast build.
* To recreate the audit in an empty scratch directory on this host, copy `patched`, the root scripts, the three root C++ sources and `AuditBridge.lean`. Set `FC_ROOT` to the checkout if the relative layout differs. Run [replay.py](replay.py) separately with arguments `fast`, `direct` and `lean`. The two build directories must be absent at startup. Running sequentially is sufficient. The driver excludes historical logs and compiles fresh in separate directories. [Fast process records](logs/status_fast.jsonl) and [direct process records](logs/status_direct.jsonl) list the individual invocations.
* Run `python -B geometry.py` in the root. Copy the three C++ review sources to `build`, change to that directory, then compile [energy_review](energy_review.cpp), [cover_review](cover_review.cpp) and [ring_review](ring_review.cpp) in `build` with `..\patched\compile2.cmd` and execute them there in that order. Run `python -B flow_review.py`, `python -B quote_audit.py` and `python -B mutation_replay.py` in the root. [The flow check](flow_review.py) includes [the exact table audit](tables.py). The submitted manuscript also gives a standalone reproduction of its own tests.
* The raw assertion failures in `logs/reject_*.log` are expected only for isolated mutants. All positive mathematical runs are required to succeed. No old log, previously compiled checker or saved optimization decision is accepted as a proof input.

