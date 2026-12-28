# Minimum density of an identifying code in the hexagonal grid

## Round 3 result

**Candidate computer-assisted proof.** For the definitions and the upper box density in the supplied question, the value is
\[
  \boxed{\displaystyle
  \inf\{\overline d(C): C\text{ is an identifying code in the hexagonal grid}\}
   = \frac{53}{126}.}
\]

Write \(\rho\) for this infimum. The supplied Lean question leaves the answer unspecified. The substantive step is the lower bound. A first integer score on 54 sites has a known average and a verified pointwise lower bound. A second redistribution uses both faces flanking each edge, including their status as payers or recipients. The exact second-stage floor is \(2\,889\,624\) in sixth-units. Hence on **every** periodic code of density \(d\),
\[
  6\bigl(917809200(d-18/43)-1381796\bigr)\ \ge\ 2889624.
\]
This gives \(d\ge53/126\). The filled-border argument below transfers the inequality to every infinite identifying code. The argument imposes no bound on the period and no additional local restrictions on the code. In particular, the 15 unresolved classes at index 132 from Round 2 are all excluded.

The proof uses [a first certificate](lower_certificate.json), [a second certificate](round3_certificate.json) and two fixed numerical functions from [Tsujimura's archived data](https://doi.org/10.5281/zenodo.24136377). They need no prior validity assumption. The mean identities follow by cancellation, and the pointwise statements are checked by exhaustive finite computations. The upper construction is due to [Salo and Törmä, Theorem 1.1](https://arxiv.org/pdf/2303.00557). The idea of pooling charges on seven faces was suggested by [Bakhodirkhodzhaev’s manuscript and supplement](https://github.com/TimurAutomation/identifying-codes-archimedean).

**Verification status.** The numerical inequalities have passed the supplied integer checkers. Lean verifies the upper bound, the periodic reduction and the algebra of both stages of the charge calculation. The full local enumerations are external to Lean. This is a candidate paper proof, pending independent review. I make no claim of priority.

### Proof map

1. Reduce to periodic markings and give an attaining one.
2. Define the score \(S\) and prove its mean is \(917809200(d-18/43)\).
3. Check \(S\ge L=1381796\). Enumerate every locally admissible word with \(S<6750000\) and isolate a set of primary words containing all centers of wholly low rings.
4. Starting with \(6(S-L)\) at each face, send high-face grants, distribute the surplus at inactive faces, and apply signed transfers between active faces. The three operations preserve the total.
5. Check all possible active centers and their compatible surroundings. Use two versions of the conditional calculation and cross-check the active inequalities by a separate recurrence.

## The grid and the density in the question

For a vertex set \(C\), put
\[
  \overline d(C)=\limsup_{n\to\infty}
        \frac{|C\cap[-n,n]^2|}{(2n+1)^2}.
\]
Here and below, a periodic marking means a doubly periodic one. A rank-two lattice of periods in \(\mathbb Z^2\) contains \(m\mathbb Z^2\) for some even \(m\ge6\), since the quotient is finite. Using this sublattice preserves parity and does not change the cell fraction. Thus the face sums may always be taken over an even square period.

Mathlib's `SimpleGraph.fromRel` symmetrizes the relation and excludes loops. Its `neighborSet` is the set of adjacent vertices. The closed neighborhood is therefore
\[
 N(i,j)=\{(i,j),(i-1,j),(i+1,j),(i,j+(-1)^{i+j})\}.
\]
The code must hit every \(N(u)\) and every \(N(u)\triangle N(v)\) for distinct \(u,v\) at distance at most two. A hit on the symmetric difference is precisely a difference in traces. Equal nonempty traces require a common vertex, so more distant pairs need no test. Each center has nine other centers to compare. Rows are formed on the infinite graph **before** identifying periodic variables.

For sites \(S\), [brick.py](brick.py) enumerates centers \(u\) in the union of the \(N(x)\) over \(x\in S\), and \(v\ne u\) in the union of the \(N(y)\) over \(y\in N(u)\). It keeps the rows contained in \(S\). This is complete because any such nonempty row contains a point of at least one defining neighborhood.

A periodic lower bound transfers to every code. Copy the pattern from \([-n,n]^2\) by the periods \((2n+6,0),(0,2n+6)\) and fill every intervening site with a codeword. The periods preserve parity. Different copied boxes are separated by at least six in one coordinate. A row has diameter at most four and thus either is hit within one copy or meets the filled region. The new code is legal and has density
\[
 \frac{|C\cap[-n,n]^2|+(2n+6)^2-(2n+1)^2}{(2n+6)^2}.
\]
For periodic codes, complete fundamental rectangles in the boxes leave only \(O(n)\) boundary sites, so the box density converges to the cell fraction. Applying a uniform periodic bound to the displayed expression and letting \(n\) grow proves it even for the liminf, hence for the requested limsup. This proves equality of the periodic and unrestricted infima without bounding the necessary periods.

### Boundary and scope of the density assertion

For these particular patches all rows can also be generated by retaining only centers whose full closed neighborhoods lie in the patch. Take their domination rows and the symmetric differences for unordered pairs with intersecting neighborhoods. The 24-site patch gives 12 domination and 30 separation rows. The 54-site patch gives 36 and 120. In general only a point of the symmetric difference can distinguish two traces. A point common to the two neighborhoods changes both traces in the same way. One must never truncate a symmetric difference extending outside a patch.

The square argument uses \(20n+35\) added sites in the period cell and has no discharging boundary term on that cell. There is also a direct boundary argument. The final balance reads words on \(G\) within two face steps of its center. A face step changes either brick coordinate by at most two and every site of \(G\) has sup norm at most six from its origin. Thus sup radius ten suffices. The high grants, shares and signed receipts cross single face edges and are uniformly bounded. Group the first-layer ordered lists under even translation, as in the mean calculation below. In each class one may normalize the first site to \((0,0)\) or \((0,1)\) according to its parity. Each such translation also has sup norm at most ten. The cancellation error on a square for any of these finitely many terms is bounded by its uniform bound times the number of sites in the width-ten boundary band, at most \(80(2n+1)\) for \(n\ge10\). Summing gives \(O(n)\).

[The paper, Section 2](https://arxiv.org/pdf/2610.32192) uses upper densities in graph balls and an infimum over centers. The supplied Lean question uses squares. The same extremal value holds in balls. In fact, on one color class the two-step moves to distinct vertices are exactly the six vectors of \(D\) below. In the basis \((2,0),(1,1)\), reaching \((a,b)\) in at most \(k\) such moves is equivalent to \(\max(|a|,|b|,|a+b|)\le k\). Each step changes these three quantities by at most one. Conversely, use opposite-sign steps \((1,-1)\) or \((-1,1)\) until one coordinate vanishes if the signs differ, and use coordinate steps for the remainder. There are \(1+3k(k+1)\) points by summing the \(6j\) points on shell \(j\). A perfect matching by vertical edges pairs the colors with displacement one. Consequently balls of radius \(r\) have order \(r^2\), every fixed-width graph annulus has order at most \(r\), and the colors have equal counts up to \(O(r)\). A fixed brick displacement has uniformly bounded graph distance on both colors. The same incidence counts and cancellations therefore have error \(O(r)\) in any ball. The attaining code has uniform phase frequencies in balls by the even translation adding two to the phase and the matching of colors. This proves the value for the paper's convention as well, without identifying the two densities pointwise for arbitrary sets.

### Formal verification of the periodic reduction

[PeriodicReduction.lean](PeriodicReduction.lean) proves equality between the original infimum and the infimum of the cell fractions for even square periods of side at least six. The four definitions from the question are unchanged. The finite numerical discharging calculation is separate.

For \(m=2n+6\), use the tile \([-n,n+5]^2\). The definition `patched` copies the code on the inner square and fills the gaps. The proof of `patch_local` shows that on any square of radius two the patched set contains a translate of the original code restricted to that square. Two distinct shift vectors would differ by at least \(m\) in one coordinate, but two possible representatives give shift differences bounded by \(2n+4\). For equal nonempty traces, a common point puts both neighborhoods in such a square. Inclusion of the translated code there suffices to recover equality of the two original traces. This proves `patch_identifying`.

If every such periodic cell has fraction at least \(b\), the patch count gives
\[
   \frac{|C\cap[-n,n]^2|}{(2n+1)^2}
       \ \ge\ 1+(b-1)\left(1+\frac5{2n+1}\right)^2.
\]
The right side converges to \(b\), yielding `finite_lower_transfer`. In the other direction, for a periodic set \(A\), `cell_count` maps a selected point \(p\) in a box of radius \(k\) and a tile point \(u\) to \((p+u,\operatorname{rep}(p))\). The second component is the selected representative in the tile. Reduction of the first component modulo \(m\) then determines \(u\). The enlarged radius \(k+n+5\) suffices for the first component. This injection proves `upper_cell`. Combining the two bounds gives `periodic_reduction`. The [axiom report](PeriodicReduction.round3.log) lists only the three standard axioms for all four theorems. No upper limit on the necessary periods follows.

## An attaining code

[UpperBound.lean](UpperBound.lean) keeps `hexGrid`, `closedNbhd`, `IsIdentifyingCode` and `upperDensity` verbatim. The periodic code is specified by
\[
 t(i,j)=(-6i-4j+((i+j)\bmod 2))\bmod126,\qquad
 M_*=26973497722367974736872614604099959047.
\]
Select a site if bit \(t(i,j)\) of \(M_*\) is one, starting at bit zero. There are 53 selected residues. Every residue has the same spatial frequency since the parity classes have equal density and translation by \((-1,1)\) adds two to the phase modulo 126. The code has rectangular periods, so these frequencies also hold for the specified boxes.

The Lean proof computes the four neighbor phases at every residue using kernel reduction. For a common codeword \(w\) in two equal traces, both centers belong to \(N(w)\). Different phases there have distinct traces already after projection to phases. Equal phases within this neighborhood force equal centers by the bounded differences of their coordinates.

For the density estimate, map a selected \(p\) in the box of radius \(n\) and \(0\le l<126\) to
\[
 \left(p+(-\lfloor l/2\rfloor-2(l\bmod2),\,
              \lfloor l/2\rfloor+3(l\bmod2)),\ t(p)\right).
\]
Lean checks injectivity, so \(126|C\cap[-n,n]^2|\le53(2(n+65)+1)^2\). Passing to the limsup and then bounding the infimum proves `PeriodicBound.upper_bound`. The [axiom report](UpperBound.round3.log) lists only `propext`, `Classical.choice` and `Quot.sound` for both this theorem and `PeriodicBound.periodic_identifying`.

## An integer lower certificate

### A local charge of known mean

Let \(F=((0,0),(1,0),(2,0),(2,1),(1,1),(0,1))\), in this cyclic order. Faces are translates by \(\Lambda=\{(x,y): x+y\text{ even}\}\). Define
\[
 D=\{(-1,-1),(1,-1),(2,0),(1,1),(-1,1),(-2,0)\},\qquad D_0=D\cup\{0\},
 \quad Q=\bigcup_{d\in D_0}(F+d),\quad G=\bigcup_{d\in D_0}(Q+d).
\]
The patches have 24 and 54 vertices. Words use lexicographic coordinate order, starting with the least significant bit. The first entry of an ordered sublist is likewise least significant. Let \(R\) denote counterclockwise \(60^\circ\) rotation about the face center and \(M\) reflection \(x\mapsto2-x\). In the embedding
\[
 (x,y)\longmapsto(\sqrt3\,x/2,\ 3y/2+(-1)^{x+y}/4)
\]
the center is \((\sqrt3/2,3/4)\). Both isometries preserve the grid and the two patches. Transforming a word transports its marked sites.

The fixed integer functions \(r,\phi\) are `rule` and `phi` from archive member `ht-verification/replay/H/certificates/equality/dual18.json`. Missing entries are zero. For \(u\) on face \(f\), define \(r(u,f)\) by a lookup on 13 sites. Start at \(u\), traverse the other five vertices in the order of \(F\), then change to the other face sharing the last edge back to \(u\). Do this for all three incident faces and retain first occurrences. For \(u\in F\) these sites all lie in \(Q\).

Let \(J\) list the \(p\in Q\) with \(p+(1,1)\in Q\) in increasing order. It has 16 sites. For a \(Q\)-word \(w\) put
\[
\begin{split}
 e(w)={}&3\cdot66220\sum_{u\in F}(55w_u-23)-3\cdot9240\\
 &+\sum_{u\in F}\left(2r(u,F)-\sum_{f\ni u,\ f\ne F}r(u,f)\right)
 +3\sum_{k=0}^5\phi(w|_{R^k J}).
\end{split}
\]
Use the rotated **order** in this formula. [faces.py](faces.py) constructs the lists and checks all \(2^{16}\) entries of \(\phi(w)+\phi(w\circ\iota)=0\), where \(\iota(x,y)=(1-x,-y)\) on \(J\).

For a periodic code of density \(d\), average over faces of a period. Each \(r(u,f)\) occurs once with coefficient two and twice with coefficient minus one. The \(\phi\) contributions cancel across face adjacencies. In the base direction the neighboring face has offset \((-1,-1)\), and translating \(R^3J\) by this offset induces exactly \(\iota\). Rotation gives the other directions. Every vertex belongs to three faces, and there are twice as many vertices as faces. For an even square of side \(m\) there are \(m^2/2\) face origins in \(\Lambda\) modulo its periods. We count every incidence on the infinite grid with its multiplicity upon projection to the period. The mean of \(e\) is
\[
 18\cdot66220(55d-23)-27720=65557800(d-18/43).
\]
Set \(E(w)=e(w)+e(Mw)\). The reflected charge has the same mean by applying the calculation to the reflected code. The cyclic rule is equivariant under rotation. Reflection averaging makes \(E\) invariant under all twelve symmetries. The checker also verifies this on the entire binary cube for generators \(R,M\). Define
\[
 B(w)=\sum_{d'\in D_0}E(w|_{Q+d'}).
\]
Restrictions to translates use untranslated order. The mean of \(B\) is \(917809200(d-18/43)\), accounting for the factors of two and seven.

### Correction on 42-site overlaps

Let \(K=G\cap(G+(2,0))\), with \(|K|=42\). The [first certificate](lower_certificate.json) gives 20,722 representatives defining a signed integer function \(p\) on patterns on \(K\). For a listed key of value \(a\), reflection in \(x\mapsto4-x\) changes the value to \(-a\), and reflection in \(y\mapsto1-y\) keeps it \(a\). Apply both operations and set every remaining entry to zero. [check_star.cpp](check_star.cpp) checks consistency. The finite inequality is
\[
 B(w)+\sum_{j=0}^5p\big((R^j w)|_K\big)\ \ge\ 1381796                \tag{1}
\]
for every \(G\)-word meeting all 156 internal rows.

The correction has zero mean. On the horizontal overlap the observations at the two ends differ by a half-turn followed by translation \((2,0)\), acting as \((x,y)\mapsto(4-x,1-y)\). This is the composition of the two key reflections and reverses the sign. Rotating gives the remaining pairs. Each face contributes once per side. The corrected score is rotation invariant by reindexing. Under \(M\), composition with the half-turn gives \((x,y)\mapsto(x,1-y)\), the price-preserving reflection on \(K\), so the score is also reflection invariant.

Averaging (1) now gives \(d\ge18/43+1381796/917809200=96395249/229452300\). This intermediate bound is strictly above \(21/50\). For the exact result we need a gain of 481,604 in the average score.

### Exhaustive coverage

1. **Low raw charge.** [stars.cpp](stars.cpp) enumerates representatives of every locally legal word with \(B<T\), where \(T=6750000\). The cutoff also supplies all low words needed in the next stage. Classify all \(2^{24}\) face words by their 42 internal rows. A center fixes 16 bits of each of its six neighbors. Precompute the minimum legal energy for each neighbor overlap. The center energy plus six independent minima is a lower bound even if the minimizing neighbors disagree. For surviving centers, try all \(2^8\) completions of each neighbor, charging only its nonnegative excess over that minimum. Join in cyclic order, checking agreement with all assigned bits and testing each newly completed internal row. Discard a branch once its bound reaches the threshold. Reduce the center by the dihedral group, then the completed word by the center stabilizer. This is justified by the invariances above. There are 5,777,479 legal face words, 5,833 candidate centers, 503 center orbits and 4,808,932 completed representatives. The lowest raw score is \(-4724004\).
2. **Any negative price.** Rotate a negative incidence to the horizontal edge. For each such oriented key the verifier fills all 12 remaining sites of \(G\), checks all internal rows, and recomputes the left side of (1) for every legal completion. It tests both reflected versions when distinct. The replay visited 41,419 negative keys, 169,652,224 completions and 56,630,140 legal completions, counting visits. Both case minima were 1,381,796 in the full replay.

Every word outside both cases has \(B\ge T\) and all six prices nonnegative. Thus no assumption about the solver finding all violations, the global extendibility of a local word, or local irreducibility is needed.

### A symbolic check on the mean

[An additional check](audit_mean.py) reconstructs the rows from the original symmetrized graph relation and verifies that they agree with the 42 and 156 rows used in the programs. It then takes the ordered site lists actually passed to the two lookup functions. Subtract from each list the even translation taking its first point to \((0,0)\) or \((0,1)\). Two resulting lists coincide exactly when the original lists are even translates. For an antisymmetric table also identify a list with its sign-reversed order permutation, negating its coefficient. Those two lookups have opposite values on every bit pattern.

The coefficients [sum to zero](audit_mean.log) in each of 12 classes for \(r\), six for \(\phi\), and three for \(p\). For \(p\), use the ordered site lists \(R^{-j}K\) because the word itself is rotated by \(R^j\). There are six selected-site terms of each parity in the paired face charge. This gives the mean claimed above directly from the two parity fractions, whose sum is \(2d\).

## Which faces must have a high neighbor?

Write \(S_x\) for the left side of (1) on the word at face \(x\). Write \(e_x=S_x-1381796\) for its excess. This subscripted quantity differs from the raw 24-site function \(e(w)\). Put \(\Delta=6750000-1381796=5368204\). A face is **high** if \(e_x\ge\Delta\) and **low** otherwise. The two cases in the preceding enumeration give the complete list of low locally admissible \(G\)-words, up to symmetry. There are 4,571,712 representatives. The score is constant on each orbit.

Number the directions in counterclockwise order from the east,
\[
 d_0=(2,0),\quad d_1=(1,1),\quad d_2=(-1,1),\quad
 d_3=(-2,0),\quad d_4=(-1,-1),\quad d_5=(1,-1).
\]
All subscripts on directions are modulo six. Put \(M_j=G\cap(G+d_j)\) in the coordinates of the central face. Let \(\pi_j\) denote extraction of the 42 bits on \(M_j\) in their induced order. Matching neighbors \(w,v\) in direction \(j\) must satisfy \(\pi_j(w)=\pi_{j+3}(v)\) because translation preserves lexicographic order.

[The first pruning program](rings.cpp) chooses a superset of the possible low centers surrounded by low neighbors. Call the 2,993 chosen orbits **primary**. We need just the implication
\[
    x\text{ low and not primary}\quad\Longrightarrow\quad
    x\text{ has a high neighbor}.                                      \tag{2}
\]
[The physical overlap checker](physical.cpp) establishes this directly, independently of the selection heuristic. For each low central representative \(w\) and side \(j\), list every oriented low word \(v\) matching \(w\) on that side. Candidate words \(v_j,v_{j+1}\) must satisfy
\[
        \pi_{j+2}(v_j)=\pi_{j+5}(v_{j+1}).
\]
For a side with fewest choices fix its word, then propagate the set of attainable overlap keys one side at a time. Check closure back to the fixed word. An actual wholly low ring determines such a closed path. Hash filters are used only for preliminary exclusions. Every true key sets its bit, and every retained comparison uses the full 42 bits. Of 3,872 preliminary candidates, 2,830 have a closed path. All 2,830 belong to the primary list, proving (2). Retaining 163 extra orbits is harmless. Later pruning levels computed by the first replay are unnecessary here.

**Active** means primary or one of the 1,234 further orbits called special in the [final certificate](round3_certificate.json). Of these further orbits, 333 are high. The checker verifies each representative's 156 rows, its score, its minimality in its dihedral orbit and disjointness from every other listed orbit. All other words are **inactive**. Every word in the plane has its status determined just by those 54 sites. The status of the code as a whole is never assumed.

## Three transfers on a period

Each face starts with \(6e_x\). We count incidences with multiplicity, even if distinct physical sites or faces represent the same class in a period. Set
\[
               t=481604,\qquad b=6t=2889624,\qquad 7t\le\Delta .
\]

### The payment rule

Every high face \(y\) sends \(e_y-t\) to each of its six neighbors, keeping \(6t\) before incoming transfers. Write \(h(z)=e_z-t\) for a high face and \(h(z)=0\) otherwise. An inactive face \(y\) now has a surplus over \(6t\) of
\[
  U_y=\sum_{z\sim y}h(z)
      +\begin{cases}
        6(e_y-t)& e_y<\Delta,\\
        0& e_y\ge\Delta.
       \end{cases}
\]
Every low inactive face has a high neighbor by the verification of the primary set, so \(U_y\ge6e_y+\Delta-7t\ge0\) in this case. For a high inactive face every summand is nonnegative.

* A low inactive face with at least one primary neighbor designates exactly its primary neighbors as recipients.
* Every other inactive face designates **all** its active neighbors. In particular a high inactive face can pass on the charge it received across high-high edges.

If there are \(k>0\) recipients, give each \(\lfloor U_y/k\rfloor\). Otherwise retain the funds. No second-stage payment goes to another inactive face. Every inactive face finishes with at least \(6t\).

### Payments on the 80 common sites

Around an active face \(x\), let \(w\) denote its oriented 54-bit word. For side \(j\), write \(v_j\) for the correspondingly oriented word at the neighboring face if it is active, and put \(v_j=0\) otherwise. All words use a common frame with the same horizontal axis. The all-zero word is illegal, so this special value is unambiguous. The seven 54-site patches together use 96 sites. At adjacent centers the two such unions intersect on exactly the 80 sites covered by the patches at the two endpoints and their two common neighbors. [The geometry check](verify_rebate.py) constructs these sets in brick coordinates.

For the edge from \(x\) in direction \(j\), rotate the four words
\[
             (w,v_j,v_{j-1},v_{j+1})
\]
by \(-60j\) degrees, so the direction now points east. The last two slots are the clockwise and counterclockwise flanks. If \(v_j=0\) the payment is zero. Otherwise look up this tuple in the [second certificate](round3_certificate.json), using zero for unlisted entries after the following expansion. Write \(M\) for the reflection \(x\mapsto2-x\) on a recentered patch, \(Y\) for \(y\mapsto1-y\) and \(A=MY\) for the half-turn. They all fix the special zero value. A row \((a,c,u,v,p)\) contributes the four entries
\[
\begin{array}{c|r}
 (a,c,u,v)&p\\
 (Ya,Yc,Yv,Yu)&p\\
 (Mc,Ma,Mu,Mv)&-p\\
 (Ac,Aa,Av,Au)&-p .
\end{array}
\]
Coincident entries must agree. Observing the same edge from the other endpoint changes the frame by a half-turn, interchanges the endpoints and interchanges the flanks. This gives the fourth tuple, so the signed receipts cancel. Reflection reverses the ordering of the flanks, giving the second tuple. Hence testing one central representative per dihedral orbit suffices. Indeed, after renormalizing the side to point east, a symmetry acts either as the identity or as \(Y\) with the flanks exchanged.

Write \(P_j\) for the signed receipt on side \(j\), zero if the center is inactive. Set \(J_x=6t\) for high faces and \(J_x=6e_x\) for low faces. For each active center we must verify
\[
 J_x+\sum_{y\sim x} h(y)+
       \sum_{y\sim x,\ y\ {\rm inactive}} q(y,x)+
       \sum_{j=0}^5 P_j\ \ge\ b,                                     \tag{3}
\]
where \(q\) is the second-stage receipt or zero. The data used to bound \(q\) can reach the second ring around \(x\). The signed prices still use the two endpoints and their common flanks.

## Checking every active center

### Encoding the ring

Fix a central word. The routine `adjacent` in [diamond.cpp](diamond.cpp) fixes the 42 bits shared with a neighbor, enumerates all \(2^{12}\) completions and rejects precisely those missing an internal row. It recomputes the seven 24-site energies and six first-layer prices. The possible choices at consecutive positions of the ring must agree on their 42 common sites. Of these, 37 sites are already in the center. The remaining five give an incoming and outgoing state in \(\{0,\ldots,31\}\) for each neighbor. Compression in lexicographic order agrees on both sides of each comparison because translations preserve this order. The geometry checks verify the ordered lists, including all wraparound cases.

For a fixed primary center \(x\) and an inactive low neighbor \(y\), let \(m_y\) be the number of directions from \(y\) admitting at least one primary word matching its overlap. This is computed by building a set of projections for each side of the primary list, over all orientations. The actual number \(k\) of recipients satisfies \(1\le k\le\min(5,m_y)\). The lower bound comes from \(x\), and the upper bound five comes from (2), since a high face cannot be primary. Thus
\[
                  q(y,x)\ge
       \left\lfloor\frac{6e_y+\Delta-7t}{\min(5,m_y)}\right\rfloor .
\]
For an inactive low word at a special center the initial lower estimate is zero. For any high neighbor the initial estimate is \(h(y)\). In all cases the cost includes only receipts from that neighbor. The signed price is treated separately.

For each side and pair of five-bit states retain the least initial cost of an inactive neighbor. A path of length zero costs zero at equal states and is otherwise impossible. For a longer path minimize over intermediate states the sum of the path cost so far and the next transition cost. This gives a lower bound for any run of inactive positions with its specified boundary states.

Enumerate all 64 masks of active positions about the center. For each nonempty mask enumerate **every concrete compatible active word** at each of those positions. Between them insert the minimum costs for the inactive runs, including the one across direction zero. With no active positions use a closed path of length six and minimize over all 32 starting states. This covers any actual ring. It is safe to allow paths that do not extend to global codes. Once the active mask and words are fixed, all signed prices are fixed. Thus a failure of the coarse cost to suffice calls only for refining the inactive contributions.

### The conditional minimum

At \(x\) record the full word of each active neighbor and zero for each inactive one. Fix an inactive word \(y\) at position \(j\). In the ring centered at \(y\), the intended recipient \(x\) lies at position \(h_0=j+3\bmod 6\). The flanks at \(j-1,j+1\) around \(x\) are at \(h_0+1,h_0-1\) around \(y\). The [geometry check](verify_rebate.py) verifies this by subtraction of physical offsets.

Each nonzero flank is fixed to its **entire** recorded word. At a zero flank the verifier requires that the word be inactive. Thus two known primary flanks, for instance, must both be counted when paying primary neighbors. The other three positions are unrestricted except for the hitting rows and overlap matches. This removes the possibility of replacing a known flank by a different word when seeking the least payment. Consecutive inactive words may still use different completions beyond the observed ring. This relaxation only lowers the estimate.

The [C++ checker](check_rebate.cpp) takes five steps around \(y\), starting and ending at the fixed \(x\). It keeps the least sum of high-neighbor payments for each full 42-bit overlap and recipient-count state. The initial sum includes \(h(x)\) and the count starts at one. The transitions are as follows.

1. For high \(y\), count every additional active neighbor.
2. For low \(y\) and primary \(x\), count only additional primary neighbors.
3. For low \(y\) and special \(x\), count active neighbors until a primary is encountered. At that point move to an absorbing state giving zero second-stage payment to \(x\).

The absorbing state is encoded by 7, distinct from all possible positive recipient counts. For an ordinary closing state, add the face's own contribution in \(U_y\), divide by the count and round down. Minimize over the closing states and add \(h(y)\). Every actual completion gives such a path. At a given step the fixed center and the required flank labels are common to all paths. The outgoing key and count determine all allowed next steps in this relaxed test, so keeping only the smallest sum in that state is safe. For fixed count, the payment is nondecreasing in the sum stored by the path. This proves the estimate. If there is no closing path the contact cannot occur. Capping the estimate at \(10^9\) only weakens a finite guarantee.

More explicitly, let \(s\) be the stored sum at closure and \(k\) the count. The candidate for \(h(y)+q(y,x)\) is
\[
 \begin{cases}
 e_y-t+\lfloor s/k\rfloor & y\text{ high},\\
 \lfloor(6(e_y-t)+s)/k\rfloor & y\text{ low},\ 1\le k\le6,\\
 0 & y\text{ low},\ k=7.
 \end{cases}
\]
The marker 7 can occur only for a special recipient at a low payer. In the second line nonnegativity follows from (2) in any actual code. The program also checks it for all retained closing states of low payers.

### Certifying a gap between active neighbors

A gap initially uses a shortest path with those estimates. If the ring could violate (3), the checker re-evaluates gaps with their fixed end words. If a gap needs \(a\) units to settle the inequality, every path containing an edge of cost already at least \(a\) suffices. Such paths can be ignored in testing for a cheaper one. Refine the terms of a minimizing path by the five-step calculation and repeat whenever its cost rises. Each term needs at most one refinement within a path search. If the minimum reaches the requested value, the checker can stop there. If the costs on a minimizing path no longer rise, the current minimum gives a valid lower bound for the gap. With no active neighbors the whole ring is a closed path, tested at every starting state. Saved gap bounds distinguish the center, starting position, length and both endpoint words. Saved payment bounds also distinguish the two flank values. A failed inequality aborts the verifier.

To see why stopping early is sound, let \(L_i\) be the current lower bound for gap \(i\), and \(D\) the deficit of the current total from \(b\). Ask for \(a=L_i+D\) at that gap. In the shortest-path test, cap the answer at \(a\). An ignored path costs at least \(a\) because every transition cost is nonnegative. Every path still considered has its cost bounded below by its sum of estimates. The least such sum capped at \(a\) is therefore always a lower bound for the actual gap cost. It can only increase after valid refinements. Replacing \(L_i\) by the maximum of the two lower bounds preserves validity, regardless of which minimizer is chosen. There are finitely many transitions, so the procedure terminates. The checks use no assumption that several independent minimizing paths can be realized simultaneously.

### Why the two implementations cover the same conditional paths

The [direct loop](check_rebate_full.cpp) generates the 4,096 completions at each of the five positions from just the fixed center \(y\). It then tests the preceding overlap using the entire key. The [faster loop](check_rebate.cpp) first imposes both this overlap and the overlap with \(y\). There are \(42+42-37=47\) prescribed bits. If the common 37 bits disagree there is no transition. Otherwise it tries all \(2^7\) assignments of the remaining bits. At a named flank it can instead try the one specified word, whose legality was already verified.

A step can be discarded if it cannot meet the prescribed next word or close the ring. An inactive word preserves all recipient counts and adds a nonnegative grant. If each output state for its outgoing key is already at most the corresponding input cost, that word cannot improve the minimum. Cached scores in this version are reused only when all 54 bits agree. The two implementations share the outer ring algorithm. The [direct replay](verify_round3_full.log) and [faster replay](verify_round3.log) use separately regenerated first-layer data and give the same counts and minimum.

### Integer replay

| Quantity | Count |
|---|---:|
| Primary, special, high special orbits | 2,993 / 1,234 / 333 |
| Active central representatives | 4,227 |
| Signed price rows before and after symmetry | 82,286 / 329,022 |
| Legal oriented center-neighbor contacts | 22,300,989 |
| Ring choices after minimizing inactive gaps | 7,918,793 |
| Shortest-path iterations in gap refinements | 438,656 |
| Distinct conditional calculations | 334,677 |
| Of these, high payers / special recipients | 149,572 / 52,778 |
| Minimum certified balance | **2,889,624** |

The last row is the least **lower bound** returned on a tested ring. It may use an estimate stopped at the target. No feasible code is discarded for having excessive cost, and there is no time cutoff in either replay. These lower estimates suffice for (3).

The local comparisons use integers, and the final density calculation uses exact fractions. For the two raw terms on a face, an absolute bound on every partial sum is
\[
  2(3\cdot9240+18\cdot66220\cdot23+
    6\cdot3\cdot66220\cdot55+42\cdot6000000)<2^{30}.
\]
The observed legal \(E\) range is \([-3495948,76230000]\). The largest absolute first and second prices are 27,677,116 and 48,270,203. Thus even seven maximal energies and six absolute first prices total less than \(10^9\), the sentinel for an illegal face. The words occupy at most 54 bits in a 64-bit unsigned integer. Scores, sums, path lengths in charge units and balances use signed 64-bit arithmetic. The unreachable cost \(2^{55}\) is far above all finite sums. Hash collisions never substitute one pattern for a different one.

## Conclusion

Fix an arbitrary even square period and let \(N\) be the number of its faces. Reversing a side is a permutation of the \(6N\) directed incidences. Thus each amount sent in the first two transfers is received once, and the signed receipts cancel. Every inactive balance is at least \(6t\) and (3) proves the same for each active one. By the mean calculation,
\[
  6N\big(917809200(d-18/43)-1381796\big)
   = 6\sum_x e_x \ \ge\ 2889624N .
\]
Since \(N>0\), it follows that
\[
 d\ge\frac{18}{43}+\frac{1381796+481604}{917809200}
   =\frac{18}{43}+\frac{1863400}{917809200}
   =\frac{53}{126}.
\]
The periodic reduction applies this to every identifying code in the exact limsup problem. The explicit code above attains the value. This closes the entire Round 2 gap \(643813/2753427600\), including all lattice indices, with no assumption of periodicity on the code being bounded.

A further consequence is that no **finite edit** of the attaining periodic code can save a codeword while preserving identification. A saving edit could be repeated on a sufficiently sparse sublattice of its periods. A hitting row would meet at most one edited region by the diameter bound, and the new periodic density would be strictly smaller.

[ChargeAccounting.lean](ChargeAccounting.lean) formalizes the first mean identity from incidence counts and antisymmetry, the nonnegative budgets, the bound on total shares, cancellation, the mean excess from the local hypotheses, and the final rational comparison. In the face lattice the reversal is \((x,j)\mapsto(x+d_j,j+3)\), and the recipient set is a set of directions, so the proof counts distinct incidences even when vertices coincide modulo a period. The [axiom report](ChargeAccounting.round3.log) records only the standard axioms. The identification of geometric data with the algebraic inputs, the numerical tables and inequalities (1), (2) and (3) are justified by the argument and the external integer checks. **The full value theorem has not been checked by Lean.**

## Additional verification by a different recurrence

The [alternate checker](audit_rebate.cpp) uses the same first-score routines and geometrical masks as the other replays. It implements the second stage separately. Its input includes a list of suggested lower bounds \(\beta\) on the combined receipt \(h(y)+q(y,x)\) for specified centers, payers and flanks. [The exporter](export_quotes.cpp) obtains them from the fast replay. Each suggestion is treated as untrusted. An omitted suggestion leaves the coarse estimate in force.

For a suggestion put \(a=\beta-h(y)\). When \(a\le0\), nonnegativity of \(q\) suffices. For \(a>0\) the floor comparison has a simpler equivalent. Provided \(x\) is a recipient,
\[
             \lfloor U_y/k\rfloor\ge a
             \quad\Longleftrightarrow\quad U_y-ak\ge0.
\]
The checker therefore minimizes a **single integer** clockwise around \(y\). Start with \(6(e_y-t)\) for low \(y\), zero for high \(y\). Add \(h(z)\) for every neighbor \(z\), including \(x\), and subtract \(a\) for every recipient. When \(y\) is low and \(x\) special, any primary neighbor would mean that \(x\) receives zero. In this case assign a penalty of \(10^{11}\) at that primary neighbor. Even all six grants together with the face's own contribution are less than \(7\cdot10^9\), so every such path would fail. Thus a nonnegative minimum proves both that \(x\) receives a share and that it is at least \(a\). The checker includes the known central contact exactly once, uses the five free overlap bits, and requires closure. This recurrence has no recipient-count or absorbing state.

For the outer test, try sequences of six labels in reverse cyclic order. A label is a concrete active word or zero. Propagate the set of reachable five-bit states, dropping a prefix only when that set is empty. For each sequence with a possible shortfall, construct the transition costs at each position using the two neighboring labels. For inactive words take the greater of the coarse estimate and any checked suggestion for the exact context. For each pair of states take the least of the costs of matching words. At a fixed active position there is only one transition. Its grant is included once, with the fixed terms. The signed receipts use a canonical four-word key and a sign, with no expanded price table.

A cyclic minimum now requires just six successive minima over the 32 states, returning to the starting state. An active word fixes the states at its position. Otherwise try all starting states. This calculation does not use the principal verifier's gap decomposition or selective path refinements. A sequence already reaching the target from the signed prices, the center and the fixed active grants needs no further test since all remaining terms are nonnegative.

The [alternate run](audit_rebate.log) validated 334,677 suggestions, 328,134 of which required a positive share. It visited 20,609,274 label tuples before enforcing closure. 6,639,326 needed the cyclic calculation, and 2,556,433 of those admitted a closed path. The certified minimum among those closed paths was 2,889,624. These counts use a different enumeration order and include prefixes that fail closure. All 4,227 central types passed.

## Finding the certificate and checking examples

The obstruction in Round 2 was that a common inactive payer could be evaluated with incompatible choices of its flanks. The new calculation keeps the recorded active flank words, accounts for their status as recipients, and also redistributes grants received by inactive high faces. It permits a low payer with no primary neighbors to pay its special neighbors. Promoting additional words to active status makes their prices and their flanks visible. An exploratory search over raw 96-site rings had already passed 20 million rings after only 137 contributing central types. This motivated minimizing over entire inactive runs.

I used cutting planes for the signed prices and combined the special sets from two search continuations. The resulting integer table reached 2,889,622, two units short. The last step was to ask whether changing each price by an integer of magnitude at most 12 would restore the missing two units. Since only six signed receipts occur, a ring can lose at most 72. I collected 256,712 near-target rows, or 255,593 distinct coefficient vectors after keeping the strongest constraint with each vector. A small change to each of 63,658 prices sufficed. The [integer repair script](snap6.py) and its [log](integer_repair.log) document this discovery. The inputs to this optional search were [the earlier table](v42best.json) and the conditional constraints generated by [flank6.cpp](flank6.cpp). The optimization software and its ring list are unnecessary for verification. The replays reconstruct the actual constraints from the grid.

As a separate consistency check, [direct evaluation on periodic examples](check_rebate_examples.py) verified the original identifying conditions, the mean, the two distributions, the reversals of all priced edges and the final balances on 40 periods. The [log](check_transfers3.log) covers 4,989 faces, 3,835 active faces and 19,160 nonzero signed receipts. The minimum is 2,889,624. For all 804 words of the known switch family on 96 sites, [the equality test](reference_prices.py) found [zero slack](snap_reference.log) in all 67 distinct compressed equations. These checks are supplementary. Neither the examples nor the properties of the switch family restrict the main proof.

[An appendix](switch_rigidity.md) gives the local rigidity result and a sharp stability inequality under a 13-site hypothesis. It does not assert a classification of all unrestricted minimizers. [The intermediate Round 3 archive](hexagonal_progress_v41.zip) preserves the earlier partial bound, period enumeration and finite-edit searches for comparison. Its tables and status predate the final certificate.

## Reproduction

This verification directory contains source, certificates, numerical inputs and logs. Copy it to a fresh directory before running the verification. The main replay uses Python 3.12, NumPy 2.4.6, and C++20 on x86-64 with BMI2. The supplied [compile script](compile2.cmd) uses the installed MSVC toolchain. Adjust the path to `vcvars64.bat` on a different installation. Keep assertions enabled in both languages. No network access, GPU, LP solver or precomputed list of legal centers is needed.

```powershell
$env:OMP_NUM_THREADS = '1'
$env:MKL_NUM_THREADS = '1'
$env:OPENBLAS_NUM_THREADS = '1'
$env:TMP = $PWD.Path
$env:TEMP = $PWD.Path
foreach ($name in @('stars','check_star','rings','physical','check_rebate')) {
    .\compile2.cmd $name
    if ($LASTEXITCODE -ne 0) { throw "Build failed for $name" }
}
python -B -u verify_rebate.py --two-parts
```

This rebuilds the [first layer](round3_first.log) and then checks the [second layer](verify_round3.log). The final printed rational lower bound must be `53/126` and the gap must be zero. Omitting `--two-parts` runs the same checker in one process. In the recorded runs each first layer was regenerated in a clean directory before checking the prices with `--reuse-first`. That option depends on the generated files. Avoid it on a first run. The earlier lower bounds printed by [verify_lower.py](verify_lower.py) are intermediate checks. The later radius-ten pruning in that script is redundant for this proof.

For the direct variant, in a **separate fresh extraction**, copy `check_rebate_full.cpp` over `check_rebate.cpp`, run the same compilation loop, then run `python -B -u verify_lower.py` and `python -B -u verify_rebate.py --reuse-first`. The single-process log is [here](verify_round3_full.log).

For the alternate recurrence, after a successful principal replay with the fast sources, run the following in that directory. The two export commands and the two audit commands each cover disjoint halves. They are shown sequentially to keep resource use low.

```powershell
.\compile2.cmd export_quotes
.\compile2.cmd audit_rebate
.\export_quotes.exe 0
.\export_quotes.exe 1
.\audit_rebate.exe 0
.\audit_rebate.exe 1
```

To reproduce the example and appendix checks after a main replay, use

```powershell
python -B -u audit_mean.py
python -B -u check_rebate_examples.py
python -B -u reference_prices.py
python -B -c "import switches; switches.verify_switch()"
python -B -u verify_rigidity.py
python -B -u verify_star13.py
```

The [Lean wrapper](lean3.ps1) runs `lake env lean -j2` from the supplied formal-conjectures checkout with the attempt file as an absolute input. The paths can be adjusted for a different checkout.

```powershell
.\lean3.ps1 UpperBound
.\lean3.ps1 PeriodicReduction
.\lean3.ps1 ChargeAccounting
```

The SHA-256 digests of the numerical inputs are

| File | SHA-256 |
|---|---|
| [Tsujimura.zip](Tsujimura.zip) | `8160a801b9216385f4e6b3c442fb70b33214f4bc23509b46710c8a1f0c016409` |
| [lower_certificate.json](lower_certificate.json) | `a2f7e3b3ff8f73290f1fcc0e0649d7e563a4976536b987166eebb83034cd4002` |
| [round3_certificate.json](round3_certificate.json) | `9d37a394910d1799da877e8456b3c9d56f6825599dd5c93e434f157557307d70` |

The proof reads only numerical data from the JSON member of the first archive. No archived code is executed. The appendix uses a separate certificate. Neither stored logs nor saved optimization data are read as proof inputs.
