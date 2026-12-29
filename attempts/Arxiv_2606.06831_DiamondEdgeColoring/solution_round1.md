# Rainbow diamonds and the size of a critical obstruction

**Status — partial progress.** I have no proof or disproof in unrestricted degree and order. The arguments below give four results for the exact D-coloring problem.

1. For every maximum degree \(\Delta=d\), any graph with at most \(d(d+1)\) edges satisfies the conjecture. In particular it holds on at most \(2(d+1)\) vertices.
2. The conjecture holds through \(d=18\), with no order restriction, by the counting argument and finite arithmetic verification below.
3. For all graphs I obtain \(\chi'_D(G)\le \binom{d+1}{2}+\lfloor d^2/32\rfloor\), with leading coefficient \(17/32=0.53125\). The proof uses list coloring in Section 6.
4. In every degree a family of pairwise conflicting edges has size at most \(\binom{d+1}{2}\). The conflict criterion and this fourth result are checked in Lean in `partial.lean`. The first three results are paper proofs. Python checks the finite arithmetic in the second and third results. Lean also checks the final real inequality in the third.

## Setup and background

The Lean source in the checkout and `original.lean` agree after newline normalization. Edges are unordered pairs. Write \(H\) for the graph on \(E(G)\) in which distinct edges conflict if they meet or, for disjoint edges, at least three of the four possible cross-edges are present. With three such links the four vertices contain a five-edge diamond with the given disjoint edges opposite. Conversely each of the two opposite pairs in the Lean definition has those three links. Extra edges are allowed. A proper vertex coloring of \(H\) using \(k\) colors gives exactly an `IsDColoring` with codomain \(\mathrm{Fin}\ k\). There is always a finite coloring by distinct labels, including the empty coloring for the edgeless graph. The natural-number infimum in the Lean source is therefore the minimum.

[Wang, *Proper edge coloring with rainbow diamonds*](https://arxiv.org/pdf/2606.06831) gives the conflict graph method and verifies the bound through degree five. [Tian and Wang](https://arxiv.org/pdf/2609.01875) give an asymptotic improvement over the earlier general estimate. I use Gallai's theorem in the vertex-critical form stated as Corollary 2 of [Stehlík, *Critical graphs with connected complements*](https://doi.org/10.1016/S0095-8956(03)00069-8). A vertex-\(k\)-critical graph with connected complement has at least \(2k-1\) vertices.

Set
\[
 M=d+1,\qquad K=\binom M2,\qquad Q=\lfloor d^2/16\rfloor .
\]
The case \(d=0\) is immediate. Suppose \(\chi(H)>K\), and take a vertex-minimal induced subgraph \(J=H[F]\) still requiring more than \(K\) colors. It is connected and vertex-\((K+1)\)-critical, since adding one vertex increases the chromatic number by at most one. Every vertex has degree at least \(K\) in \(J\). Also write \(F\) for the graph of the selected edges on the original vertices. Diamonds used for \(J\) are always tested in \(G\). Write \(n\) for the number of vertices incident to \(F\), \(m=|F|\), \(f(x)=d_F(x)\), and \(\delta_x=d-f(x)\).

We can take \(G\) to be \(d\)-regular for these counts. Take two copies and join corresponding vertices of degree less than \(d\), repeating until all degrees are \(d\). Each operation preserves the preceding graph as an induced subgraph, hence preserves \(J\), with \(F\) kept in one copy. Vertices outside the support of \(F\) have deficit \(d\). All order and edge bounds on the original graph will be deduced from the support and size of \(F\).

## 1. Counting a closed conflict neighborhood

Write \(S_x=N_G[x]\). For \(uv\in F\), put
\[
 W=S_u\cap S_v,\qquad U=S_u\cup S_v,\qquad P=U\setminus W,\qquad
 t=|S_u\setminus S_v|,\quad s=M-t.
\]
Then \(|W|=s\), \(|P|=2t\), and both endpoints belong to \(W\). Write \(e(A)\) and \(e(A,B)\) for the counts of \(F\)-edges inside a set and across disjoint sets. The closed neighborhood size in \(J\) is
\[
 h_{uv}=e(W)+e(W,P)\ \ge K+1.                                      \tag{1}
\]
Indeed its edges have one end in \(W\) and the other in \(U\). This also counts all incident edges, including \(uv\) once.

Of the \(s\cdot 2t\) possible links between \(W\) and \(P\), exactly \(2t\) are excluded in advance, one from each private vertex to the endpoint it misses. Call the other pairs eligible. Count a **loss** for each eligible pair missing from \(F\), and write \(D_{uv}\) for the sum of those losses, all \(\delta_w\) for \(w\in W\), and \(e(W,V\setminus U)\). Summing degrees in \(W\) gives the exact identity
\[
 2(h_{uv}-K)=t(d-2t)-D_{uv}.
\]
Consequently
\[
 0\le D_{uv}\le B(t):=t(d-2t)-2,\qquad h_{uv}\le K+Q.                 \tag{2}
\]
At \(w\in W\), its deficit plus its outgoing edges beyond \(U\) equals \(d-|N_F(w)\cap U|\). This counts every \(G\)-neighbor outside \(U\), plus the missing \(F\)-links to \(G\)-neighbors inside \(U\). Also \(D_{uv}\ge2(\delta_u+\delta_v)\). Every missing incident edge at an endpoint costs two units, either two deficits inside \(W\), or a deficit and a missing eligible pair.

We have \(1\le t\le \lfloor d/2\rfloor-1\). The quadratic bound gives \(0<t<d/2\). For odd \(d=2j+1\), the remaining possibility \(t=j\) gives at most \(2d-1+(d-1-t)(d-2)=K\) in (1), by counting the stars and at most \(d-2\) other links per common open neighbor. This is impossible.

## 2. A critical obstruction has more than \(2K\) edges

First suppose \(\overline J\) is disconnected. Its components give join factors of \(J\), of orders \(m_i\) and chromatic numbers \(k_i\). A join has all edges between factors, so chromatic numbers add and each factor is vertex-critical. Set \(e_i=m_i-k_i\), \(e=\sum e_i=m-(K+1)\). A vertex in factor \(i\) has degree at least \(m-m_i+k_i-1=K+e-e_i\). By (2),
\[
 e-e_i\le Q-1.
\]
Taking two different factors gives \(e\le 2(Q-1)\). In a nonsingleton factor we have \(k_i\ge3\) since the only vertex-critical graphs of chromatic numbers one and two are \(K_1,K_2\). Gallai's theorem on that factor gives \(e_i\ge k_i-1\), hence \(k_i\le 3e_i/2\). The number \(l\) of singleton factors, exactly the universal vertices of \(J\), satisfies
\[
 l\ge K+1-\tfrac32 e\ge K+1-3(Q-1)>0.
\]
In particular \(m=K+q\) with \(1\le q\le Q\), by applying (2) at a universal vertex. We also have
\[
 K-l<\tfrac32 q.                                                     \tag{3}
\]

Let \(T_0\) be the set of original endpoints of the \(l\) universal edges. Since \(m>K\), the support size is \(n=M+r\) with \(r>0\). For any universal edge \(ab\) all of \(F\) is counted in (1), so its \(U\) contains the support, \(r\le t<d/2\), and \(|W|\le M-r\).

Call a support vertex \(v\) low if \(\delta_v<r\). There is at least one since the total deficit on the support is \(rd-2q<rn\). **Every low vertex satisfies \(T_0\subseteq S_v\).** Indeed, if \(a\in T_0\setminus S_v\), take a universal edge \(ab\). Then \(v\notin W\), and all its \(F\)-neighbors must lie in \(W\setminus\{a\}\). Thus \(f(v)\le d-r\), a contradiction.

Write \(|T_0|=M-p\) with \(p\ge0\) and let \(Y_0\) denote the \(r+p\) other support vertices. We claim
\[
 q\le rp.                                                           \tag{4}
\]
If \(T_0\) contains no low vertex, \(rd-2q\ge r(M-p)\), which suffices. Otherwise take a low \(v\in T_0\). Since \(T_0\subseteq S_v\), at least \(r\) members of \(Y_0\) lie outside \(S_v\). They are independent in \(F\), by applying (1) to a universal edge at \(v\). Thus \(e(Y_0)\le rp+\binom p2\). Each \(x\in T_0\) has at most \(p+\delta_x\) neighbors in \(Y_0\). For low \(x\) there are at most \(p\) slots in \(S_x\) outside \(T_0\), and otherwise \(|Y_0|=r+p\le p+\delta_x\). Now
\[
 \begin{aligned}
 2m&=\sum_{x\in T_0} f(x)+ e(T_0,Y_0)+2e(Y_0)\\
 &\le (M-p)(d+p)+2rp+p(p-1)=2K+2rp,
 \end{aligned}
\]
proving (4).

Hence \(p>0\). Since \(l\le\binom{M-p}{2}\), (3) gives
\[
 p(2d+1-p)/2\le K-l<3q/2\le3rp/2.
\]
This forces \(p>2d+1-3r>d/2\). But \(p\le M\) gives \(p(2d+1-p)/2\ge pd/2>d^2/4\), contradicting \(3q/2\le 3d^2/32\). This eliminates the disconnected-complement case.

Gallai's theorem now gives
\[
                        m\ge 2K+1.                                  \tag{5}
\]
In particular a counterexample must have more than \(d(d+1)\) edges and more than \(2(d+1)\) nonisolated vertices. The argument applies separately to each connected component with a common degree bound.

### A shorter proof just for conflict cliques

This is the part formalized as `conflictClique_card_le`. Suppose the edges of any subgraph \(F\subseteq G\) pairwise conflict. If \(n\le M\) the result follows at once. Otherwise, for every vertex \(a\) in its support, choose a support vertex \(x\notin S_a\) and any \(F\)-edge \(xy\). The support lies in \(S_x\cup S_y\), while \(N_F(a)\cup\{x\}\subseteq S_x\cap S_y\). Thus \(n+f(a)\le 2d+1\). Since \(f(a)\le d\), \(nf(a)\le d(d+1)\). Sum over the support and divide by \(2n\). Equality in the resulting edge bound occurs for \(K_{d+1}\).

## 3. Local constraints for the bounded-degree proof

For Sections 3–5 assume \(1\le d\le18\). The script `verify_bounds.py` exhausts small tuples of integers. It does not assume a bound on the order of a counterexample. The inequalities to be checked and why they are necessary are detailed below.

### Connectivity on the original vertices

Although \(J\) is connected, a priori \(F\) on its support might be disconnected. In that event some \(uv\in F\) conflicts with an edge in another \(F\)-component. In the notation of (1), let \(i,j\) count vertices of \(W,P\), respectively, outside the \(F\)-component of \(uv\). Include vertices with no \(F\)-edges in those counts. Then \(1\le i\le s-2,\ 0\le j\le 2t,\ i+j\ge2\). At the two endpoints \(\delta_u+\delta_v\ge 2i+j\), so \(2(2i+j)\le B(t)\). We further have
\[
 B(t)\ \ge\ 2i+j+i(M-i-j)+i(2t-j)+(s-2-i)j.                         \tag{6}
\]
The first term counts endpoint deficits. Each of the \(i\) outside common vertices has at most \(i+j-1\) possible \(F\)-neighbors inside \(U\), giving the second term. The last two terms are eligible links missing across the component cut, with the endpoints omitted. The loop `component_tests` finds no such tuple. Thus \(F\) is connected on its support.

### Root and two-step overlaps

Choose \(u\) with smallest deficit \(\mu\). Let \(S=N_F[u]\), so \(|S|=M-\mu\) and \(S\subseteq S_u\). Let layer \(i\) mean the vertices at distance \(i\) from \(u\) in \(F\). For \(x\notin S\) put \(b(x)=|S_x\cap S|\), the number of its \(G\)-neighbors in \(S\).

Each edge type \(t\) satisfies \(B(t)\ge\mu(M-t)\). The loop `edge_types` uses this and the range in Section 1. Let \(T\) be the largest retained type when there is one. Empty ranges are impossible for nonempty \(F\). The only possible \(\mu\) are \(0,1,2\) in the degree range considered.

For a path \(u-v-z\) with \(z\) in layer 2 put
\[
 A=S_v\setminus S_u,\quad A'=S_v\setminus S_z,\quad
 D=S_u\setminus S_v,\quad D'=S_z\setminus S_v,
\]
\[
 a=|A|=|D|,\quad b=|A'|=|D'|,\quad l=|A\cap A'|,\quad
 I=S_v\cap S_u\cap S_z,\quad q=|I|=M-a-b+l,\quad j=|D\cap D'|.
\]
Here \(b\) without an argument is an edge type. The full overlap \(|S_u\cap S_z|\) is \(q+j\). Thus \(q+j-\mu\le b(z)\le q+j\).

The following counts control these parameters. Let \(P_v=K-e(S_v)\). The number of \(F\)-edges leaving \(S_v\) is \(2P_v-\sum_{x\in S_v}\delta_x\). By (1),
\[
 h_{uv}=e(S_v)-e(A)+e(S_v\cap S_u,D)
\]
and the analogous formula holds for \(vz\). The two boundary counts together count twice only edges from \(I\) to \(D\cap D'\). Write \(Z\) for the number of boundary edges counted by neither. Summing the two lower bounds \(h\ge K+1\) gives
\[
 qj\ge 2+\sum_{x\in S_v}\delta_x+e(A)+e(A')+Z.                       \tag{7}
\]
In particular \(qj\ge 2+M\mu\), so \(1\le j\le\min(a,b)\).

When \(\mu=0\), \(u,z\) are nonadjacent in \(G\). We have \(z\in A\setminus A'\) and \(u\in A'\setminus A\), so \(l<\min(a,b)\). Counting the edges at \(z\) to the other \(a-l-1\) vertices of \(A\setminus A'\) and those at \(u\) to the other \(b-l-1\) vertices of \(A'\setminus A\) yields
\[
 qj\ge a+b-2l.                                                      \tag{8}
\]
Indeed all those links are in \(G\), and any missing from \(F\) can be charged to the corresponding endpoint deficit in (7).

The loop `overlap_table` enumerates exactly these relaxed necessary conditions. Write \(L\) for the minimum retained value of \(b(z)\). In particular every vertex in layer 2 has at least \(L\) neighbors in the root set \(S\) in \(G\).

### Two refinements when the root has full degree in \(F\)

Here \(\mu=0\), so \(S=S_u\).

* If \(z\) has at least \(c\) missing \(F\)-links to its \(G\)-neighbors in \(S\), the right side of (8) increases by \(c\). These losses at \(z\) cannot have been charged for links within \(A\), since \(A\cap S=\varnothing\).
* Suppose \(y\) is in layer 3 and is \(G\)-adjacent to the intermediary \(v\) on \(u-v-z\). Then
  \[
                         qj\ge d+a-2l.                              \tag{9}
  \]
  To see this, \(y\in A\), and no \(F\)-neighbor of \(y\) lies in \(S\). Each \(F\)-edge at \(y\) inside \(S_v\) therefore contributes to \(e(A)\). At most one, \(yz\), was already counted in (8). Of the \(F\)-edges from \(y\) outside \(S_v\), none enter the first boundary count and at most \(b=|D'|\) enter the second. All others contribute to \(Z\). Thus the additional contribution including \(\delta_y\) is at least \(d-b-1\). There is also \(\delta_v\ge1\), since \(vy\notin F\). This proves (9). The argument does not need \(yz\in F\).

Let \(L_*\) be the least \(b(z)\) permitted by (9) within the overlap table, or \(M+1\) for an empty range.

## 4. The third and fourth layers

We show that every layer 3 vertex has \(b(y)\ge3\) and there is no layer 4. For an edge \(zy\) from layer 2 to 3, or from layer 3 to 4, use \(W,U,P,s,t\) from (1) with these endpoints. Put
\[
 X=b(z),\quad Y=b(y),\quad C=W\cap S,\quad c=|C|,\quad
 p=|P\cap S|=X+Y-2c,\quad R=W\setminus(C\cup\{z,y\}),\quad r=s-c-2.
\]
Thus \(0\le c\le s-2,\ c\le X,Y\le c+t,\ c+p\le M-\mu\). Neither endpoint belongs to \(S\).

Here are two useful counts. If every \(x\in C\) has at most \(T_0+\mu\) neighbors outside \(S\) in \(G\), it has at least
\[
 o(T_0)=\max(0,M-\mu-T_0-c-p)
\]
neighbors outside \(U\), by counting \(S_x\cap S\). Moreover the eligible misses from \(C\) to \(P\setminus S\) number at least
\[
 \max\{0,c(2t-p-T_0-\mu+2)+e_G(C,R)\}.
\]
Indeed \(z,y\) and neighbors in \(R\) already occupy slots outside \(S\). All \(2t-p\) private candidates outside \(S\) per \(x\in C\) are eligible. We can always use \(T_0=T\) since for \(x\in S\setminus\{u\}\) the type of \(ux\) is at most \(T\), and \(u\) has just \(\mu\) neighbors outside \(S\).

### Deleting impossible layer 3 types

Suppose \(z\) is in layer 2 and \(y\) in layer 3 with \(Y\le2\). If \(\mu=2\), then \(Y\ge X-t\ge L-T\ge3\) in every case, as checked in `third_layer`. Hence take \(\mu\le1\). The root cannot be in \(W\), as that would require two links outside \(S\) at \(u\). Set \(h=\mathbf1_{u\in P}\), so \(0\le h\le\min(\mu,p)\).

If \(h=0\), every \(x\in C\) has a restriction on the type \(a\) of \(ux\). The vertex \(y\) lies in \(S_x\setminus S_u\) and has no \(F\)-neighbor in \(S\). In the loss at \(ux\) it therefore misses at least \(M-a-1-\mu\) eligible links into \(S_u\cap S_x\). Also \(\delta_x\ge1\) and each of the other \(M-a-1\) common vertices costs at least \(\mu\). Thus
\[
 B(a)\ge (M-a-1)\mu+M-a-\mu .
\]
For \(h=0\) let \(T_0\) be the greatest retained \(a\) satisfying this inequality, or zero if none, which forces \(c=0\). For \(h=1\) use \(T_0=T\).

Start with all tuples \((t,X,Y,c,h)\) satisfying the ranges above, \(t\) a retained type, \(L\le X\le M\), \(0\le Y\le2\). For a fixed \(Y\), let \(\mathcal P_Y\) be the pairs \((X',c')\) occurring at this \(Y\) among the current tuples. Set
\[
 c_{\min}=\min_{\mathcal P_Y}c',\qquad
 w_{\min}=\min_{\mathcal P_Y}
 \begin{cases}
 c'&\text{if }\mu=0\text{ and }X'<L_*,\\
 \mu&\text{otherwise}.
 \end{cases}
\]
Each other edge \(wy\in F\) with \(w\) in layer 2 must be represented in the same table. In particular \(\delta_w\ge w_{\min}\). In the first branch, none of the \(c'\) common vertices in \(S\) can have an \(F\)-link to \(w\), since such a link would give the intermediary in (9) and force \(X'\ge L_*\).

Split \(R\) into three classes of sizes \(i,j,k\).

* The \(i\) vertices in layer 2 with \(wy\in F\) each cost at least \(w_{\min}\). Also each has at least \(\max(0,c+c_{\min}-Y)\) neighbors in \(C\) in \(G\), by intersecting two subsets of \(S_y\cap S\).
* The \(j\) vertices in layer 2 with \(wy\notin F\) cost at least one deficit each and another unit each at \(y\), separate from the \(Y\) missed links of \(y\) to \(S\).
* The \(k\) other vertices have no \(F\)-neighbor in \(S\). Each costs at least \(\mu\) in deficit and misses all \(p\) private links to \(S\).

The number of missed eligible links from \(W\setminus C\) to \(P\cap S\) is at least \(Y-c+kp+(i+j)h\). This includes the missing links at \(y\) and those at each of the \(i+j\) vertices to the private root, when present. Independently, each private vertex in \(S\) has \(s-c-1\) eligible candidates in \(W\setminus C\) and at most \(T+\mu\) neighbors outside \(S\). Use the larger of these two lower bounds. Each \(x\in C\) loses its link to \(y\) inside \(U\) and has its \(o(T_0)\) outside neighbors. Consequently some \(i,j,k\ge0\) with \(i+j+k=r\) must satisfy
\[
\begin{aligned}
 B(t)\ge{}&\mu+\max(\mu,Y+j)+c(1+o(T_0))+i w_{\min}+j+k\mu\\
 &+\max\{p\max(0,s-c-1-T-\mu),\,Y-c+kp+(i+j)h\}\\
 &+\max\{0,c(2t-p-T_0-\mu+2)+i\max(0,c+c_{\min}-Y)\}.              \tag{10}
\end{aligned}
\]
The two maxima on the last two lines count disjoint sets of eligible pairs.

Delete every tuple failing this test, recompute the two minima and repeat. By induction no tuple of an actual edge can ever be deleted. The verifier reaches the empty set for every \(d\le18\). For instance, with \(\mu=0\) the table sizes at \(d=16\) are \(15,6,3,0\), and at \(d=18\) they are \(15,9,4,0\). Thus \(b(y)\ge3\) throughout layer 3.

### Excluding layer 4

Now suppose \(z\) is in layer 3 and \(y\) in layer 4. Then \(X\ge3\), and neither endpoint has an \(F\)-neighbor in \(S\). Let \(j\) count vertices of \(R\) in layer 2. They miss their link to \(y\) and have at least \(\max(0,L-p-c)\) neighbors outside \(U\), by counting their neighbors in \(S\). The other \(r-j\) vertices have no \(F\)-neighbor in \(S\). Each \(x\in C\) misses both endpoint links. The two endpoints miss a total of \(p\) eligible private pairs to \(S\). Using the two counts at the start of this section, with \(T_0=T\), gives
\[
\begin{aligned}
 B(t)\ge{}&\max(\mu,X)+\max(\mu,Y+j)+p+c\max(\mu,2+o(T))\\
 &+(r-j)(\mu+p)+j\max(\mu,1+\max(0,L-p-c))\\
 &+\max(0,c(2t-p-T-\mu+2)).                                        \tag{11}
\end{aligned}
\]
This includes the case \(\mu=2\) where \(u\) itself could belong to \(C\). The loop `fourth_layer` finds no tuple satisfying (11). Connectivity of the support rules out every subsequent layer.

## 5. Summing the degrees of the obstruction

Split layer 3 into exceptional vertices in \(S_u\setminus S\), at most \(\mu\) of them, and ordinary vertices outside \(S_u\). Let \(b_0\) count all \(G\)-edges from \(S\) to ordinary layer 3 vertices. None belongs to \(F\).

At a fixed \(F\)-neighbor \(v\) of \(u\), each ordinary layer 3 neighbor in \(G\) consumes at least \(M-a-1-\mu\) eligible misses and one unit of \(\delta_v\) in the loss at \(uv\), where \(a\) is its type. Different such neighbors charge distinct pairs and distinct units of \(\delta_v\). Consequently
\[
 b_0\le(d-\mu)\max_a\left\lfloor\frac{B(a)}{M-a-\mu}\right\rfloor,
\]
with \(a\) ranging over the retained types.

The number of \(G\)-edges leaving \(S\) is at most \(\mu+(d-\mu)(T+\mu)\). We need one more bound. Some \(v\in N_F(u)\) has at least \(j=\lceil b_0/(d-\mu)\rceil\) ordinary layer 3 neighbors in \(G\). At \(uv\), use
\[
 K+1\le h_{uv}\le e(S_u)+e(S_u\cap S_v,S_v\setminus S_u).
\]
Each of the \(a\) private vertices in \(S_v\setminus S_u\) contributes at most \(d-a\) to the second term, since it misses \(u\). The designated \(j\) vertices each contribute at most \(\mu\). Hence \(K-e(S_u)\le a(d-a)-1-j(d-a-\mu)\). There are at most \(2(K-e(S_u))\) edges of \(G\) leaving \(S_u\), and at most \(\mu(M-\mu)\) from \(S\) to \(S_u\setminus S\). Thus the following bounds the number of \(G\)-edges leaving \(S\).
\[
 A=\min\left\{\mu+(d-\mu)(T+\mu),\quad
 \mu(M-\mu)+2\max_a\{a(d-a)-1-j(d-a-\mu)\}\right\}.
\]
We can discard \(A<b_0\).

Layer 2 contains at most \(\lfloor(A-b_0)/L\rfloor\) vertices. There are at most \(\lfloor b_0/3\rfloor\) ordinary layer 3 vertices. Every layer 3 vertex has \(F\)-degree at most \(d-3\). On \(S\) the sum of the deficits is at least both \(b_0\) and \(\mu(M-\mu)\). This gives
\[
\begin{aligned}
 2m\le{}& d(M-\mu)-\max(b_0,\mu(M-\mu))\\
 &+(d-\mu)\left\lfloor\frac{A-b_0}{L}\right\rfloor
   +(d-3)\left(\left\lfloor b_0/3\right\rfloor+\mu\right).             \tag{12}
\end{aligned}
\]
For every \(1\le d\le18\), `verify_bounds.py` checks that this is at most \(2dM=4K\) for every allowed integer \(b_0\). This contradicts (5), which requires \(2m\ge4K+2\). This completes the bounded-degree argument.

No edge type survives at degrees 1 through 3. The table gives the largest upper bound across the possible root deficits for each remaining degree.

| \(d\) | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound on \(2m\) | 24 | 35 | 54 | 70 | 104 | 126 | 170 | 209 | 276 | 304 | 378 | 435 | 530 | 589 | 684 |
| Necessary \(2m\) from (5) | 42 | 62 | 86 | 114 | 146 | 182 | 222 | 266 | 314 | 366 | 422 | 482 | 546 | 614 | 686 |

## 6. A general upper bound by list coloring a small set

For every finite simple graph I obtain
\[
 \boxed{\displaystyle \chi'_D(G)\le K+\left\lfloor\frac{d^2}{32}\right\rfloor.} \tag{13}
\]
The quadratic coefficient is \(17/32=0.53125\). The argument for \(d\ge50\) uses no bounded-degree search. The only additional external theorem here is [Noel, Reed and Wu, *A Proof of a Conjecture of Ohba*](https://arxiv.org/abs/1211.1999), that graphs of order at most twice their chromatic number plus one have list chromatic number equal to their chromatic number.

**List consequence of Section 2.** Any set of at most \(2K\) edges of \(G\) is \(K\)-choosable in the conflict graph, with all conflicts tested in the ambient graph. First it is \(K\)-colorable, since otherwise a minimal obstruction within the set contradicts (5). For a set of size at most \(K\) use greedy list coloring. For larger sets split color classes until there are exactly \(K\) nonempty independent sets. Completing all edges between different classes gives a supergraph of chromatic number \(K\) on at most \(2K\) vertices. Apply the stated list theorem to this supergraph.

Let \(d>0\), \(g=\lfloor d^2/32\rfloor\), and suppose the conflict graph is not \((K+g)\)-colorable. Choose a fresh vertex-minimal obstruction \(H[F]\) to this larger palette and regularize as before. This time \(h_e\ge K+g+1>K+d^2/32\) for every \(e\in F\). Use the same notation \(S_x,\delta_x\) and again choose a root \(u\) of minimum deficit \(\mu\), with \(S=N_F[u]\). Put
\[
 \rho=\frac12,\qquad \lambda=\frac{\mu}{d},\qquad
 \beta(x)=x-2x^2-\frac1{16}.
\]
For type \(t=xd\), (2) is now strengthened to
\[
 0\le\mu(M-t)\le D_e<d^2\beta(x).
\]
Thus \(x+\lambda<43/100\). Indeed \((43/100-x)(1-x)-\beta(x)=3(x-81/200)^2+17/40000>0\), and \(\lambda(1-x)<\beta(x)\).

### The edges to remove

Let \(A\) consist of the vertices at \(F\)-distance at most two from \(u\), and let \(\mathcal B\) be all edges of \(F\) with at least one endpoint in \(A\). For this argument \(F\) need not be connected on its support. We first show
\[
                  |S_v\cap S|>d/2\quad(v\in A).                    \tag{14}
\]
For \(v=u\) or a neighbor in \(F\) the stronger bound \(1+57d/100\) follows from \(x+\lambda<43/100\). For a layer 2 vertex, the argument of (7) replaces the constant 2 by \(2(g+1)\), hence
\[
 qj>d^2/16+M\mu,\qquad |S_v\cap S|\ge q+j-\mu
 >d\left(2\sqrt{1/16+\lambda}-\lambda\right)\ge d/2.
\]
The final inequality follows by squaring, since \(0\le\lambda\le1\).

For \(z\notin S_u\) put \(b_z=|S_z\cap S|\) and \(B_0=\sum_{z\notin S_u}b_z\). Every \(v\in N_F(u)\) has fewer than \((43/100-\lambda)d\) neighbors outside \(S_u\), so \(B_0\le(d-\mu)(43/100-\lambda)d\). Also \(K-e(S_u)\ge B_0/2\), by counting the unused degree slots within \(S_u\). Summing the boundary counts for \(uv\) over \(v\in N_F(u)\) as in Section 3 gives
\[
 (d-\mu)(B_0/2+d^2/32)
 <\sum_{z\notin S_u} b_z(b_z+\mu).
\]
Indeed \(z\) occurs for precisely \(b_z\) choices of \(v\), and each time at most \(b_z+\mu\) incident edges into \(S_u\) can count.

Let \(n_*\) count layer 2 vertices outside \(S_u\). Every \(b_z\le d-\mu\), and for these \(n_*\) vertices we also have \(b_z>\rho d\). Using \((b_z-\rho d)(b_z-(d-\mu))\le0\) on these vertices and \(b_z+\mu\le d\) on the others gives
\[
 \sum b_z(b_z+\mu)\le (1+\rho)d B_0-n_*(d-\mu)\rho d .
\]
The total layer 2 size \(n_2\le n_*+\mu\) therefore satisfies
\[
 \frac{n_2}{d}<
 \lambda+2\big[(1+\lambda/2)(43/100-\lambda)-1/32\big]
 =319/400-57\lambda/100-\lambda^2\le319/400.                         \tag{15}
\]

In fact every \(v\in A\) has fewer than \(43d/200\) neighbors in \(G\) outside \(A\). For the root this follows from \(\lambda(1-x)<\beta(x)\le1/16\) and \(x<43/100\). For the others choose an \(F\)-edge \(av\) with \(a\in S\) and let its type be \(t=xd\). Thus \(|S_a\cap S|>1+57d/100\). Every \(w\in S_v\setminus A\) has no \(F\)-neighbor in \(S\).

* If \(w\in W\), its \(F\)-degree inside \(U\) is at most \(|U\setminus S|-1\). It therefore costs at least \(|U\cap S|-t\) in deficit and outgoing edges.
* Otherwise \(w\in P\) and it misses at least \(|W\cap S|-1\) eligible links, where \(|W\cap S|\ge|S_a\cap S|-t\).

Each costs more than \((57/100-x)d\), using distinct contributions to \(D_{av}\). The claim follows because
\[
 (43/200)(57/100-x)-\beta(x)
 = 2(x-243/800)^2+167/320000>0 .
\]
Only layer 2 can send \(F\)-edges out of \(A\), so
\[
 2|\mathcal B|\le d(M-\mu)+(1+43/200)d n_2 <2dM,
\]
by (15) and \((1+43/200)319/400<1\). In particular \(|\mathcal B|\le2K\).

### External conflicts

Fix an edge of \(\mathcal B\), with one endpoint \(v\in A\), and use \(W,U,P\) from Section 1 for this edge. Normalize the following sizes by \(d\).
\[
 i=|W\setminus A|/d,\quad j=|P\setminus A|/d,\quad
 r=|W\cap S|/d,\quad p=|P\cap S|/d,\quad \varepsilon=1/d .
\]
Then \(r+p>1/2\) since \(S_v\subseteq U\), \(j+p\le2x\), and \(i\le43/200\) by the outside-neighbor bound at \(v\). Every conflict outside \(\mathcal B\) has both endpoints outside \(A\), one in \(W\) and one in \(U\). There are at most
\[
             d^2 i\big((i-\varepsilon)/2+j\big)                    \tag{16}
\]
such conflicts. We may assume \(i>0\), hence \(i\ge\varepsilon\).

* Every \(w\in W\setminus A\) has no \(F\)-neighbor in \(S\). Within \(U\) its \(F\)-degree is at most \(|U\setminus S|-1\le d(1+x-1/2)\), so it costs at least \(d(1/2-x)\) in deficit and outgoing edges.
* Every vertex of \(P\setminus A\) misses all links into \(W\cap S\), of which at most one is ineligible. This contributes at least \(d^2j\max(0,r-\varepsilon)\) eligible misses.
* At most one of the two endpoints of our edge is outside \(A\). Each other vertex of \(W\setminus A\) misses all eligible links to \(P\cap S\), contributing in total at least \(d^2(i-\varepsilon)p\).

These counts are disjoint. With \(m_0=\max(0,r-\varepsilon)\), they give
\[
             i(1/2-x)+(i-\varepsilon)p+jm_0\le\beta(x).             \tag{17}
\]

**Small values of \(d\).** For \(1\le d<50\) use integers \(I=di,\ J'=dj,\ P'=dp,\ R=\lfloor d/2\rfloor+1\). By (14), \(|U\cap S|\ge R\). The unnormalized count behind (17) gives
\[
 I(R-t)+(I-1)P'+J'\max(0,R-P'-1)\le t(d-2t)-2(g+1).
\]
The loop `check_small_exterior` in `verify_bounds.py` checks every \(1\le t<\lfloor d/2\rfloor,\ 1\le I\le43d/200,\ P',J'\ge0,\ P'+J'\le2t\) passing this test. Each satisfies \(\binom I2+IJ'\le g\).

**All \(d\ge50\).** Here is the real inequality formalized as `exterior_estimate` in Lean. We have \(\varepsilon\le1/50\).

If \(j\le i-\varepsilon\), (17) implies \(i(1/2-x)+j(1/2-\varepsilon)\le\beta(x)\) since \(p+m_0\ge1/2-\varepsilon\). Using \(j<1/4\) gives
\[
 (i-\varepsilon)/2+j\le i/2+2\beta(x)-2i(1/2-x)
 \le 1/8+i^2/4,
\]
where the last step completes the square in \(x\). Multiplying by \(i\le43/200\) gives less than \(1/32\).

Otherwise put \(q_0=j-i+\varepsilon>0\). From (17),
\[
 0\le q_0m_0\le D:=\beta(x)+1/100-(49/50-x)i .
\]
In particular \(i\le21/200\), since \((49/50-x)21/200-\beta(x)-1/100\) is a positive quadratic with negative discriminant. If \(q_0\le1/8\) then \((i-\varepsilon)/2+j\le 3i/2+1/8<29/100\), which suffices. Otherwise \(m_0\le8D\), and \(j\le2x-p\le 2x-12/25+8D\). It follows that
\[
 \begin{aligned}
 (i-\varepsilon)/2+j
 &\le i/2+2x-12/25+8D\\
 &\le 53/80-(121/25)i+i^2 \le 53/80-4i .
 \end{aligned}
\]
The middle inequality completes the square in \(x\) at \(5/16+i/4\). Finally \(i(53/80-4i)\le(53/80)^2/16<1/32\). This bounds (16) by \(g\) after taking the integer part.

By minimality, \(F\setminus\mathcal B\) can be colored with \(K+g\) colors. At every edge of \(\mathcal B\) at most \(g\) colors are forbidden by outside conflicts. We thus have lists of at least \(K\) colors on at most \(2K\) vertices. The list consequence of Section 2 extends the coloring, a contradiction. This proves (13).


## 7. Computational search and verification

`explore.py` builds the conflict relation using (1) and peels vertices of degree below \(K\). It colors surviving components by saturation degree, then restores the peeled vertices in reverse order. It also runs a Boolean coloring solver on 34 small instances, breaking color symmetry on a greedy clique. A vertex must receive at least one label and conflicting vertices cannot share a label. Choosing the first true label therefore gives a coloring. Every produced coloring and every bit of the conflict relation was checked by another construction, enumerating the stars and the book at each spine. A book consists of the spine and both edges to every common neighbor. Pairwise distinct colors within each book are equivalent to the diamond requirements together with properness.

| Input family | Instances | Some conflict degree at least \(K\) | Nonempty \(K\)-core | SAT calls |
|---|---:|---:|---:|---:|
| NetworkX graph atlas, orders 0–7 | 1,253 | 9 | 2 | 2 |
| Regular samples, orders 8–24 | 1,170 | 276 | 59 | 18 |
| Circulant offset sets, orders 8–20 | 3,040 | 263 | 28 | 7 |
| Complete multipartite graphs by integer partitions, orders 8–20 | 2,669 | 73 | 34 | 7 |
| Cycle, complement-of-cycle and path blowups | 168 | 13 | 0 | 0 |
| Random graphs, orders 10–40 | 480 | 1 | 0 | 0 |
| **Total** | **8,780** | **635** | **123** | **34** |

The counts include repeats across families. No counterexample was found. The search supplies upper-bound certificates for the tested instances. Color counts from the heuristic need not be optimal.

Two useful obstructions to a pure greedy proof are \(K_{6,6,6}\), whose conflict graph has 108 vertices and degree 82 against \(K=78\), and \(K_{5,5,5,5}\), whose conflict graph has 150 vertices and degree 133 against \(K=120\). In each case a disjoint pair is compatible precisely when the two edges join the same two parts. These graphs have easy colorings by using a separate palette for each pair of parts and a proper bipartite coloring within the pair. They illustrate the gap between a large minimum conflict degree and a large chromatic number.

### Targeted search beyond the proved ranges

`switched.py` checked 60 additional regular graphs with \(19\le d\le36\) and more than \(2K\) edges. It starts with two balanced complete multipartite graphs. Three degree-preserving switches create a diamond across the two copies. Further switches vary the interiors while preserving the marked diamond. All 60 received verified colorings. There were 24 nonempty \(K\)-cores, 19 cores larger than \(2K\) in total and 15 with a **single connected component** larger than \(2K\).

The smallest degree in the last group was 25. Two six-partite graphs with parts of size five gave 60 vertices, 750 edges, \(K=325\) and a connected conflict core of 743 vertices. Every edge in that core was internal to one of the two original blocks. The verified coloring used 87 colors on the whole graph. The input is reproduced by `switched(6,5,0,260613331)`. See `switched.log`. Counting both searches gives 8,840 instances, before the separate chain test.

### Why a global core size argument fails in large degree

There are arbitrarily large connected conflict subgraphs even with minimum degree at least \(K+\lfloor d^2/32\rfloor\), at one fixed \(d\). Take a chain of at least two copies of the complete five-partite graph with parts of size \(s\ge18\). In each copy mark separate left and right edges with disjoint endpoints. Between the right edge of one copy and the left edge of the next, add three of the four cross-links. Take \(F\) to be all edges internal to the copies. Then \(d=4s+2\) and \(H[F]\) is connected through the marked diamonds. Within a copy, the closed conflict neighborhood of an edge has size
\[
             10s^2-(s-1)^2=9s^2+2s-1>K+\lfloor d^2/32\rfloor .
\]
The difference before flooring is \(s^2/2-17s/2-33/8>0\) for \(s\ge18\).

Nevertheless, \(20s+3\) colors suffice for the whole graph. Alternate two disjoint palettes between copies. In each copy give each of the ten pairs of parts a palette of \(s\) colors and use the sum modulo \(s\) of the local indices. Distinct edges of the same color within a pair of parts are disjoint and have only two cross-links. Use three fresh colors for the three connecting edges at each cut. Connecting edges at different cuts are disjoint and have at most one cross-link because the two marked edges within each copy are vertex-disjoint. This is a genuine D-coloring, including diamonds that use connecting edges.

`chain.py` checks three copies for \(s=18\). It obtains 270 vertices, 9,726 edges, \(d=74,\ K=2775\), a connected selected set of 9,720 edges with minimum closed conflict count 2,951, and a 363-color D-coloring. See `chain.log`. Thus any general proof using (5) must exploit more than connectivity and the minimum conflict degree.


### Reproduction

From the attempt directory, using Python 3.12 with NetworkX 3.6.1 and python-sat 1.9.dev27 for the search, run

```powershell
python -B -u explore.py
python -B -u switched.py
python -B verify_bounds.py
python -B audit_counts.py
python -B chain.py
```

The arithmetic verifier needs only the standard library. It exits with an assertion failure if any required integer exclusion fails. It reports success through degree 18 and separately checks 703,741 tuples in the exterior estimate for degrees 1 through 49. The output and search summaries are in `bounds_check.log` and `explore.json`.

As a separate consistency check, `audit_counts.py` evaluates the unrelaxed counts on 360 regular hosts with selected edge subsets. It uses the actual conflict sizes instead of assuming criticality. The run checked 23,519 closed neighborhoods, 93,936 two-step identities, 1,002 instances of the designated intermediary argument, 14,785 layer-3 inequalities, 3,519 layer-4 inequalities and 22,959 charges at root edges. See `audit.log`. This stress test is separate from the exhaustive arithmetic argument.

The Lean file contains the original definitions and three partial theorems. With the attempt directory as the starting location, the check is

```powershell
$work = (Get-Location).Path
$env:LEAN_NUM_THREADS = '2'
$env:TEMP = $work
$env:TMP = $work
Push-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
try { lake env lean -j2 "$work\partial.lean" } finally { Pop-Location }
```

The compiler exited with code 0. All three `#print axioms` lines report exactly `[propext, Classical.choice, Quot.sound]`. See `lean_check.log`. No Lean proof of `d_chromatic_index_le` is claimed.

## 8. Remaining obstruction

The unrestricted conjecture remains open in this work. At \(d=19\), the component test (6) first allows \((t,i,j)=(4,1,1)\) and \((5,1,1)\). Their respective lower bounds on loss are 41 and 42 against budgets 42 and 43. These tuples are necessary conditions only. They do not supply graphs. Even for connected \(F\), the layer and volume estimates above would need to be sharpened.

There is a concrete structural restriction here. For \(d=19\) each selected edge that sees a different \(F\)-component sees **exactly one** edge outside its own component, since the two outside vertices in \(U\) can support only one edge. Thus all such conflicts form a matching in \(J\). A possible next step is to control the lists left by that matching. It would suffice, for example, to prove that each affected component is \((K-1)\)-choosable in the ambient conflict graph. The chain construction shows why a size bound for a whole connected conflict core cannot work uniformly. For the general estimate in Section 6, the extra palette pays for conflicts outside the chosen set. Reaching the original palette requires a way to recover those colors or a sharper structural reduction.
