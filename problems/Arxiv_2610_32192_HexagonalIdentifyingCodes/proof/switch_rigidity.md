# Independent switches and local rigidity

This appendix uses the notation, the mask \(M_*\), and the phase \(t(i,j)\) in the [main proof](solution.md). The main lower bound holds without any of the local hypotheses below.

Use vertex coordinates \((x,y,s)\) with \(s=0,1\), corresponding to the brick vertex \((y-x,x+y+s)\). Neighbors of \((x,y,0)\) are \((x,y,1),(x-1,y,1),(x,y-1,1)\). The hitting conditions have 11 templates up to translation, five of size four and six of size six.

There is additional freedom in the upper construction. For every vertex \(a=(i,j)\) of phase 102 in the original formula \(t(i,j)\), one may independently move the codeword at \(a+(0,-1)\), of phase 107, to \(a\). Conversely every phase-107 site has a phase-102 site directly above it. These two sites are at graph distance three in the brick wall. [switches.py](switches.py) verifies all local constraints for the original mask and the mask with these two bits swapped.

To prove independence, two distinct switch anchors have difference \((u,v)\) with \(u+v\) even and \(3u+2v\equiv0\pmod {63}\). If sites in the two pairs were within sup distance four, we would have \(|u|\le4, |v|\le5\). This forces \(3u+2v=0\), so \((u,v)=(2k,-3k)\) with \(k\) even, hence \(k=0\). Each required row therefore meets at most one pair. Its pattern is identical to that in one of the two verified uniform masks. All choices are legal, and only pairs crossing a box boundary can change the count in the box. This contributes \(O(n)\), so every member of the family has density \(53/126\). In particular, the choices on pairs wholly contained in a box yield at least \(2^{(2n+1)^2/126-O(n)}\) different restrictions of codes of that density. A single isolated switch gives a code with no nonzero translation period. Any such period would have a multiple preserving the base code and therefore the nonempty finite set of changed sites.

## A local characterization of the switch family

Call a pattern **reference** if it occurs in *some* independent-switch construction described above, allowing all translations preserving parity and all twelve symmetries about the face center. The choice of construction in this definition is local. It may initially be different for each tested patch. Write
\[
 H=\bigcup_{d\in D_0}(G+d),\qquad |H|=96 .
\]

**Rigidity theorem.** For an arbitrary binary marking of the plane, the following conditions are equivalent.

* The whole marking is a single reference construction, with one global frame and phase and arbitrary choices on its independent pairs.
* On every edge between neighboring faces, the restriction to their two overlapping 24-site patches, i.e. the **16 sites in their intersection**, is reference.

In particular the second condition already implies that the marking is an identifying code of density \(53/126\). No additional hitting constraints are used in proving this implication.

### Constructing the finite dictionaries

Write \(g_i=R^i\) for \(0\le i<6\) and \(g_{6+i}=R^i M\) for \(0\le i<6\). For a recentered patch \(S\) the [verifier](verify_rigidity.py) constructs all words as follows. Choose one \(g_i\) and \(m\in\mathbb Z/63\). At \(v\in S\) use the base bit of phase \((t(g_i v)+2m)\bmod126\), where \(t(i,j)\) is the phase function of the original upper construction. All even phase shifts occur by translation by \((-1,1)\). For every occurrence of phase 102 or 107 in the transformed patch, record its anchor, the site itself in the first case and the site directly above it in the second. Toggle the marked bits of any subset of the distinct anchors, pairing them by their actual coordinates. This includes switches with only one site in the patch. The independence argument for the upper construction proves that every word so obtained occurs. Conversely the list covers every allowed restriction.

### Propagating the 16-site tests

Each of the six overlap dictionaries at a face has 231 words. Join them on their actual shared sites to obtain 388 possible 24-site words. For a current word set on \(S\), take seven copies on \(S+d\), \(d\in D_0\), and enumerate their consistent unions. At each step group new words by restriction to sites already assigned and try every word in the matching group. This gives all extensions by induction. Retain as possible central words exactly the center restrictions of the extensions. A global marking satisfying the tests survives every deletion. At a stable set, use the whole set of extensions as input at the next patch size.

| Sites | Numbers of retained words, starting with the input | Extensions from the final stable set |
|---:|:---|---:|
| 24 | 388, 376, 370, 370 | 2,242 |
| 54 | 2,242, 1,120, 808, 694, 658, 634, 598, 594, 594 | 888 |
| 96 | 888, 804, 804 | 1,092 |

All 804 remaining words on \(H\) are reference. The [integer enumeration](rigidity3.log) checks set inclusion of the known reference words at every stage. Thus it suffices for the rest of the proof to assume that **every \(H\)-word is reference**.

### Decoding the global frame

Each reference word on \(H\) has exactly two labels \((i,m),(i+3,49-m)\), with \(i\in\{0,1,2,6,7,8\}\) and the phases taken modulo 63. Use the first label. For a face step \(d\), put \((u,v)=g_i(d)-g_i(0)\) and \(\delta_i(d)=-3u-2v\bmod63\). This increment is independent of the starting face. In brick coordinates the isometry is affine on translations by vectors of even coordinate sum, as follows directly from the embedding.

In each of the six directions, matching two reference words on the full 80-site overlap gives 724 possible overlap keys and 888 ordered word pairs. For **all 5,328 pairs**, the second label equals \((i,m+\delta_i(d))\) when the first is \((i,m)\). Thus on the connected face lattice a single orientation and the phase of one face determine all labels. The transport formula agrees with taking the same global isometry and phase throughout the plane. At every site outside the switch pairs the bit is now determined. Both sites of any switch pair are seen together in some patch, since the transformed \(H\) contains \((0,0),(0,-1)\) and the anchor has even parity in that frame. Exactly one of the two sites is selected. This gives the claimed single construction.

A period in the face lattice \(\Lambda=\{(x,y):x+y\equiv0\bmod 2\}\) preserves the decoded label, since it translates a face patch to a face patch in the same frame. For each orientation the six increments include 1, so the kernel of the phase homomorphism on \(\Lambda\) has index 63. If \(P\) is any rank-two period lattice, then \(P\cap\Lambda\) is contained in that kernel. In particular
\[
  63\mid[\Lambda:P\cap\Lambda],\qquad
  [\mathbb Z^2:P]\,[P:P\cap\Lambda]=2[\Lambda:P\cap\Lambda].
\]
The second factor on the left is either 1 or 2. Both are coprime to 63, so \(63\mid[\mathbb Z^2:P]\). This argument only decodes translations that preserve the face lattice.

## A sharp inequality on 13-site vertex stars

Let the star of a vertex be the union of the three hexagonal faces incident to it. This is a 13-site patch. The reference dictionary on either type of vertex has 174 words. A marking whose every vertex star is reference is identifying, because the star contains the full graph ball of radius two. In particular it contains the neighborhoods of any two centers sharing the central vertex. A single reference occurrence on this star guarantees domination at the vertex and separation for every such pair.

Here is a quantitative result under this weaker local hypothesis. Let \(d_n\) denote the selected fraction of the brick square of radius \(n\), and \(q_n\) the fraction of face origins in that square whose \(H\)-word is **not** reference. Then
\[
                    126d_n-53\ \ge\ q_n-O(1/n).                     \tag{4}
\]
Consequently the infimum in the star-restricted problem is exactly \(53/126\). Among doubly periodic markings satisfying the star restriction, equality holds precisely for members of the independent-switch family. For a nonperiodic marking equality forces \(q_n\to0\), which allows exceptional sets of zero density.

**Proof of (4).** Join the six allowed 13-site stars about the vertices of \(F\) to get 722 possible words on \(Q\). Apply the same extension and central-restriction test as above. At 24 sites the central counts are \(722,698,698\), yielding 13,768 extensions on \(G\). At 54 sites they are
\[
     13768,\ 8226,\ 6128,\ 5228,\ 5000,\ 4952,\ 4940,\ 4940 .
\]
The extensions of the stable set give 38,260 possible words on \(H\). Keeping all of these is safe whether or not they occur globally.

On \(K'=H\cap(H+(2,0))\), use the separate [integer price table](star_certificate.json), with \(D'=10^{10}\) as its scale. The key order is the lexicographic site order. Reflecting \(x\mapsto4-x\) reverses the sign, reflecting \(y\mapsto1-y\) preserves it, and unlisted keys have price zero. Let \(p'\) be this expanded table. The [independent checker](verify_star13.py) proves, for every one of the 38,260 words without symmetry reduction,
\[
   D'\big(21|w\cap F|-53\big)
       +\sum_{j=0}^5 p'((R^j w)|_{K'})
       \ \ge\ D'\mathbf{1}_{\{w\ \text{not reference}\}}.           \tag{5}
\]
The left side vanishes on all 804 reference words. See the [replay](star13.log). The fixed finite table is the only numerical input to (5) besides the given upper mask. The signed payments cancel at every internal edge by the half-turn argument used for (1). In the sum over faces with origins in a brick square, at most \(O(n)\) boundary incidences remain. Every interior vertex belongs to three faces and the number of face origins is half the square's area up to \(O(n)\). Hence the mean of \(|w\cap F|\) is \(6d_n+O(1/n)\), proving (4). For a periodic marking the same calculation over a period is exact. Any nonreference \(H\)-word would then have positive frequency, and the decoding theorem applies when there are none.

**Sharpness.** In the axial vertex coordinates above take the bit of the integer 38352171 at position \(2(x-3y)+s\bmod28\). There are 12 selected classes out of 28. The checker verifies all 28 stars, all 252 physical trace comparisons, and all 14 face classes. Every star is reference, while none of the 14 words on \(H\) is reference. Thus \(126(12/28)-53=1\) and \(q_n\to1\). The coefficient of \(q_n\) in (4) cannot be increased.

**Scope.** The original question imposes no star restriction. The unrestricted lower bound above does not use it. The argument also rules out improvement by a marking with a zero-density set of forbidden stars. Indeed (5) requires only the original star tests within nine face steps of its center, since there were two extension steps at 24 sites and seven at 54 sites. Each offending star can invalidate the check at only a bounded number of centers. The left side is bounded on the entire cube, so a zero-density exceptional set adds only \(o(1)\) to the averaged error. For a minimizer whose forbidden stars have zero density, the nonreference 96-site words also have zero density.

For an explicit version, let \(r_n\) be the fraction of vertices with forbidden stars in the brick square. The largest price magnitude in (5) is \(250D'\). Its normalized left side is always at least \(-53-6\cdot250\), even when the center fails the test. Every bad star can affect at most \(3(1+3\cdot9\cdot10)=813\) tested centers, using its three incident faces and a radius-nine ball. The ratio of vertices to face origins tends to two with error \(O(1/n)\). Accounting separately for tests near the boundary gives the unrestricted inequality
\[
              126d_n-53\ \ge\ q_n-2526804\, r_n-O(1/n).
\]
This deliberately coarse constant is \(2\cdot813\cdot(54+6\cdot250)\). It gives the stated zero-density implication.
