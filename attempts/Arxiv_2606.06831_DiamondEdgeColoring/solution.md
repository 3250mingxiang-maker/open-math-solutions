# Rainbow diamonds — Round 2

**Round 2 — partial progress.** The unrestricted conjecture remains open in this work. I have neither a proof in all degrees nor a counterexample. I obtain the following results for the exact coloring in `original.lean`, with no restriction on the number of vertices.

* **Exact bound through maximum degree 65.** The new proof uses a shorter list of colors on a component, joint counts along paths, and an inequality propagated to all distances. At degree 19 it handles the external matching left over in Round 1. Larger degrees allow more than one external conflict.
* **For every maximum degree** \(d\), the bound is
  \[
     \chi'_D(G)\le \binom{d+1}{2}+\lfloor d^2/50\rfloor .
  \]
  The coefficient of \(d^2\) is \(0.52\), down from \(17/32\) in Round 1. A cut inside a closed neighborhood controls both the size of a set to recolor and its external conflicts.
* The short-list lemma in Section 7 works for every \(d\ge16\) and saves up to \(\lceil 2(d-2)/5\rceil\) colors on sufficiently small sets of the specified edge types.
* A new all-degree special case is given in Section 4. The exact bound holds if \(G\) is regular and every edge has at least \(K\) **other** conflicts, where \(K=\binom{d+1}{2}\). This includes a regime where greedy deletion cannot start.

These are combinatorial proofs with exact arithmetic checks. Lean checks the eight supporting statements in `round2.lean` and the earlier results in `partial.lean`. The original theorem has not been formalized here. The original order bound, clique proof and obstructions to a greedy argument remain useful. I reproduce the needed preliminaries in Sections 1 and 2. The earlier report, including the 8,840 coloring tests, is preserved in [solution_round1.md](solution_round1.md).


## Setup and background

The Lean source in the checkout and `original.lean` agree after newline normalization. Edges are unordered pairs. Write \(H\) for the graph on \(E(G)\) in which distinct edges conflict if they meet or, for disjoint edges, at least three of the four possible cross-edges are present. With three such links the four vertices contain a five-edge diamond with the given disjoint edges opposite. Conversely each of the two opposite pairs in the Lean definition has those three links. Extra edges are allowed. A proper vertex coloring of \(H\) using \(k\) colors gives exactly an `IsDColoring` with codomain \(\mathrm{Fin}\ k\). There is always a finite coloring by distinct labels, including the empty coloring for the edgeless graph. The natural-number infimum in the Lean source is therefore the minimum.

[Wang, *Proper edge coloring with rainbow diamonds*](https://arxiv.org/pdf/2606.06831) gives the conflict graph method and verifies the bound through degree five. [Tian and Wang](https://arxiv.org/pdf/2609.01875) give an asymptotic improvement over the earlier general estimate. I use Gallai's theorem in the vertex-critical form stated as Corollary 2 of [Stehlík, *Critical graphs with connected complements*](https://pagesperso.g-scop.grenoble-inp.fr/~stehlikm/papers/Ste03.pdf). A vertex-\(k\)-critical graph with connected complement has at least \(2k-1\) vertices.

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

### From ordinary coloring to lists

I use [Noel, Reed and Wu, *A Proof of a Conjecture of Ohba*](https://arxiv.org/abs/1211.1999). A graph on at most twice its chromatic number plus one vertices is chromatic-choosable. Consequently, whenever a graph on at most \(2P\) vertices is \(P\)-colorable, it is \(P\)-choosable. For order at most \(P\) use greedy coloring. Otherwise split independent color classes into exactly \(P\) nonempty classes and complete the graph between different classes. The theorem applies to that supergraph. In particular, by (5), **any set of at most \(2K\) edges is \(K\)-choosable** in the ambient conflict graph.

## 3. Two path inequalities

These inequalities concern a set \(F\) of selected edges with \(h_e\ge K+\eta\) on every selected edge, for an integer \(\eta\ge1\). We use \(\eta=1\) in the exact bound and \(\eta=\lfloor d^2/50\rfloor+1\) in the general estimate. The budget in (2) becomes \(t(d-2t)-2\eta\). Write \(\mu=\min_x\delta_x\), and let \(T\) be any upper bound on the edge types. The finite computations take the largest type surviving \(\mu(M-t)\le t(d-2t)-2\) and the range of Section 1.

### A two-edge path and the links it forces

Take an \(F\)-geodesic \(u,v,z\) of length two. The chord \(uz\) can belong to \(G\), but it is absent from \(F\). In \(S_v\), let \(I,X_*,Y_*,D\) consist respectively of vertices in both \(S_u,S_z\), in just the first, in just the second, and in neither. Let
\[
 a=|S_v\setminus S_u|,\quad b=|S_v\setminus S_z|,\quad
 l=|D|,\quad q=|I|=M-a-b+l,\quad J_0=(S_u\cap S_z)\setminus S_v,\quad j=|J_0|.
\]
In particular \(|X_*|=b-l,\ |Y_*|=a-l,\ |S_u\cap S_z|=q+j\).

The boundary of \(S_v\) in \(F\) has size \(2(K-e(S_v))-\sum_{w\in S_v}\delta_w\). In \(h_{uv}\), the internal contribution is \(e(S_v)-e(Y_*\cup D)\), and the boundary contribution counts edges with both endpoints in \(S_u\). Use the analogous expression for \(h_{vz}\). The two boundary counts duplicate precisely the edges from \(I\) to \(J_0\). Let \(Z_0\) count boundary edges used by neither. Then
\[
 qj\ \ge\ e(I,J_0)\ \ge\ 2\eta+\sum_{w\in S_v}\delta_w+
             e(X_*\cup D)+e(Y_*\cup D)+Z_0.                   \tag{6}
\]
In particular \(qj\ge2\eta+M\mu\) and \(1\le j\le\min(a,b)\).

Here is the additional constraint. Let \(\sigma=1\) if \(uz\) is absent from \(G\), and \(0\) otherwise. Remove \(u,z\) from \(X_*,Y_*\), leaving \(X,Y\) with sizes \(m,n\) in increasing order after interchanging sides if necessary. Each side loses \(\sigma\) vertices. Put
\[
 B_*=qj-2\eta-\sigma(m+n),\qquad H_*=M-T-q-j-2+2(1-\sigma).
\]
When \(\sigma=1\), the \(m+n\) links from \(u\) to \(X\) and \(z\) to \(Y\) exist in \(G\). Charge each to the corresponding internal edge in (6) or to the deficit at \(u\) or \(z\). Independently, \(B_*\ge l(d-q)\). Indeed every incidence of a vertex in \(D\) other than to \(I\) costs a unit in (6), including the deficit for any unused slot. Edges inside \(D\) occur in both internal counts. This test is used separately, with no subtraction of \(l(d-q)\) in the next test.

For \(x\in X\), set
\[
 c_x=\delta_x+|N_F(x)\cap(X\cup D)|+
                  |N_F(x)\setminus(S_v\cup S_u)|.
\]
On \(Y\) exchange \(X,u\) with \(Y,z\). The last term belongs to \(Z_0\) because \(x\notin S_z\). Each charge in the remaining budget occurs at most twice, so
\[
       \sum_{x\in X\cup Y}c_x\le 2B_* .                           \tag{7}
\]
Each \(x\) on a side of size \(s\) has at least \(s-1-c_x\) selected neighbors on the other side. Outside the charged terms and the other side, there are at most \(M-s\) slots in its own end star. In particular \(2B_*\ge n(n-m-1)\).

For an \(F\)-edge \(xy\) between the sides, \(c_x+c_y\ge H_*\). To see this, count \(S_x\cap S_y\). The vertices in \(I\cup J_0\) give at most \(q+j\), reduced by two when \(uz\in G\) since \(u,z\) are then in \(I\) and neither can count. Outside this set the two vertices \(x,y\) may count for free. Within \(S_v\) every other common neighbor is charged at an endpoint on its own side or belongs to \(D\). When \(uz\notin G\), neither removed root can be common. Outside \(S_v\), any further common neighbor is outside at least one corresponding end star and is charged there. A missing \(F\)-link uses its unit of deficit. Now use \(|S_x\cap S_y|\ge M-T\).

With \(r=\min c_x\), this proves
\[
 2B_*\ \ge\ (m+n)r+(m-1-r)_+(H_*-2r)_+.                        \tag{8}
\]
Here \(x_+=\max(x,0)\). At least \((m-1-r)_+\) neighbors of a minimizing vertex have cost at least \(H_*-r\). If \(H_*>0\), testing \(0\le r\le H_*\) suffices, as truncation at \(H_*\) cannot increase the right side. Both sides are nonempty in this case, since \(m\ge M-T-q-\sigma\). When \(H_*\le0\) the code omits (8).

A useful real version, `sideBound` in Lean, is that for \(H\ge0,\ m\ge H+j+1,\ n\ge m\), the right side with \(H\) in place of \(H_*\) is at least
\[
                       7H^2/8+jH.                                  \tag{9}
\]
For \(2r\le H\) expand and use \(2r^2-Hr\ge-H^2/8\). For \(2r\ge H\) the first term alone suffices. The Lean version allows any nonnegative unit in place of 1, so it also applies to normalized sizes.

### A three-edge path

For a selected edge \(f\) write \(a_i(f)\in\{0,1,2\}\) for the number of its ends in the full closed star of vertex \(v_i\). Then the indicator that \(f\) counts toward \(h_{v_iv_{i+1}}\) is \(P(a_i,a_{i+1})=\mathbf1_{a_i+a_{i+1}\ge3}\). If \(a_0+a_3\le2\), direct consideration of these four integers gives
\[
 P(a_0,a_1)+2P(a_1,a_2)+P(a_2,a_3)\le a_1+a_2.                  \tag{10}
\]
In any three-edge \(F\)-path some \(f\in F\) must have \(a_0(f)+a_3(f)\ge3\). Otherwise summing (10) gives at most \(4K\), since the sum of incidences on each star is at most \(Md\). The three closed counts give at least \(4K+4\eta\). This proves in particular that the two end stars intersect. Lean verifies the pointwise and summed inequalities as `pathPointwise` and `pathOverlap`. Section 5 strengthens this argument by using the full distribution of the four stars.

## 4. An all-degree case and the boundary count

Choose a root \(u\) of minimum deficit, put \(S=N_F[u]\), and use distance layers of \(F\) in the component of \(u\). Write \(D_0=d-\mu\), and \(b_z=|S_z\cap S|\) for \(z\notin S\). For \(v\in N_F(u)\) set \(a_v=|S_v\setminus S_u|\), \(D_v=S_v\setminus S_u\), and for \(z\in D_v\) set \(g_{vz}=|N_F(z)\cap S_u\cap S_v|\). Count an appearance for each such pair \(v,z\). Then
\[
 B_0=\sum_v a_v=\sum_{z\notin S_u}b_z,\qquad
 \sum_{z\in D_v}g_{vz}\ge B_0/2+\eta,\qquad
 g_{vz}\le\min(b_z+\mu,d-a_v).                                    \tag{11}
\]
Indeed at least \(B_0\) host links leave \(S_u\), so \(K-e(S_u)\ge B_0/2\), and \(h_{uv}\le e(S_u)+\sum g_{vz}\). The second cap on the gain uses the missing link \(uz\). A vertex outside \(S_u\) without an \(F\)-neighbor in \(S\) has gain at most \(\mu\).

**Special case.** Suppose \(G\) is \(d\)-regular and every edge has at least \(K\) other conflicts. Take \(F=E(G)\) and work on each connected component. By (10), no shortest path has length three, so the diameter is at most two. For a layer-two vertex \(z\), put \(c=q+j=b_z\). If \(c<d/4\), take \(T=\lfloor d/2\rfloor-1\). Then \(H_*\ge d/2-c>d/4\), and \(m\ge H_*+j+1\). Equations (8) and (9) contradict \(2qj\le c^2/2<d^2/32\). Thus \(b_z\ge d/4\).

For \(x=a_v/d\le1/2\) and \(b=b_z/d\in[1/4,1]\),
\[
 x\left(1/b+8\min(b,1-x)-4\right)\le1 .
\]
Below \(1-x\) the expression is convex in \(b\), and above it decreases. At \(1/4\) it is \(2x\). At \(1-x\) the claim follows from \(1-2x\ge0\) and \(4x(1-x)\le1\), by multiplying through by \(1-x\). Use this inequality at each appearance, first summing over \(D_v\) and then over \(v\). Each layer-two vertex contributes \(d\) through the \(1/b\) terms. The gain terms contribute at least \(8(B_0/2+1)\) by (11), against a subtraction \(4B_0\). Hence \(d\) times the layer-two size is at most \(d^2-8\) when \(d>0\). Each component has at most \(2M\) vertices, proving the exact coloring bound by (5). If there is a longer shortest path its first three edges would already contradict (10), so this argument covers arbitrary order.

## 5. Four closed stars in the finite-degree proof

For Sections 5–7 suppose \(4\le d\le65\) and \(F\) is the minimal obstruction to \(K\) colors. Thus \(\eta=1\). Degrees 1–3 have no possible type. The C++ verifier `round2_finite.cpp` uses only integer arithmetic and does not bound the order of \(G\). Its first output for each \(d,\mu\) is a pair \(L,L_0\) of lower bounds on \(b_z\) in layer 2, with \(L_0\) applying to the ordinary vertices \(z\notin S_u\). Its next conclusion is
\[
              b_y\ge Z:=\lceil d/4\rceil\qquad(y\text{ in layer 3}).   \tag{12}
\]

### Upper bounds for a fixed diagram of three or four stars

On a shortest path of \(s=3\) or \(4\) vertices label each vertex by its mask of memberships in the \(s\) full closed stars. The first bit has value 1. Write \(R_a\) for the mask of path vertex \(a\), and \(n_i\) for the number of **other** vertices of nonzero mask \(i\). Given nonnegative integer weights \(\gamma_a\) on the path edges, let \(V(i,j)\) be the sum of the weights of the edges for which the two masks together occupy at least three of the four endpoint positions. By (1),
\[
             \sum_{xy\in F} V(i_x,i_y)
             =\sum_a\gamma_a h_{a,a+1}\ge(K+1)\sum_a\gamma_a .        \tag{13}
\]
Here the path vertices are numbered by position. A zero mask contributes zero on every edge. Among the path vertices only the consecutive pairs are selected.

The following is an elementary upper bound for the left side, valid for **any** nonnegative integer prices \(\alpha_a,\lambda_i\). Put \(s_a=d-\mu-\deg_{\rm path}(a)\). For an off-path vertex of mask \(i\), let \(f\subseteq i\) be the subset of path vertices incident to it in \(F\). In the four-vertex case exclude subsets containing both ends, since the path is shortest. Write \(|i|\) for the number of set bits. Set
\[
 V_i^*=\max_f\left\{\lambda_i\min(d-|i|,d-\mu-|f|)
               +\sum_{a\in f}\big(V(i,R_a)-\alpha_a\big)\right\}.
\]
With \(N_{ij}=n_i n_j\) for \(i<j\) and \(N_{ii}=\binom{n_i}{2}\), the upper bound is
\[
 \sum_a V(R_a,R_{a+1})+\sum_a\alpha_a s_a+
 \sum_i n_i V_i^*+
 \sum_{i\le j} N_{ij}\big(V(i,j)-\lambda_i-\lambda_j\big)_+.          \tag{14}
\]
Indeed at most \(s_a\) selected links leave the path at \(a\). At a vertex of mask \(i\), at most \(\min(d-|i|,d-\mu-|f|)\) selected edges go to other off-path vertices, by the host and selected degree bounds respectively. Pay the two prices on each such edge, and allow every possible pair its positive remainder. This proves (14). The prices need not be optimal. The procedure `Dual::possible` tries several choices and moves individual prices by units. It rejects only on a strict inequality between (14) and (13), with a direct re-evaluation for every rejection. In particular the search for a price vector introduces no optimization assumption.

### Exhaustion of the diagrams

For three vertices take \(a,b,l,q,j\) from Section 3. The seven nonzero mask counts **before removing the path vertices**, in order, are
\[
             a-j,\ l,\ b-l,\ b-j,\ j,\ a-l,\ q .
\]
The loop `triples` takes all retained types \(a,b\), \(0\le l\le\min(a,b)\), \(1\le j\le\min(a,b)\), and both values of the chord indicator. It applies (6)–(8), subtracts the three known path masks, tests nonnegativity and uses (14). Let the smallest remaining \(q+j\) be \(L'\), and the minimum with absent chord be \(L'_0\). Empty minima are assigned \(M+1\) since in this case the corresponding path does not exist. Set \(L_0=L'_0-\mu\), and \(L=L'-\mu\) if \(\mu>0\) or \(L=L_0\) otherwise. These are valid for a root of minimum deficit since \(S_u\setminus S\) has size \(\mu\), and when \(\mu=0\) the first chord has to be absent.

For four vertices \(u,v,z,y\) combine two retained triples with the same middle edge type \(b\). Denote their other types by \(a,t\), and their triple and outside intersections by \(q_1,j_1,q_2,j_2\). Within each of the four cells determined by \(S_v,S_z\), we know the following sizes.
 
| Cell | Size | In \(S_u\) | In \(S_y\) |
|---|---:|---:|---:|
| both | \(M-b\) | \(q_1\) | \(q_2\) |
| first only | \(b\) | \(M-a-q_1\) | \(j_2\) |
| second only | \(b\) | \(j_1\) | \(M-t-q_2\) |
| neither | unrestricted | \(a-j_1\) | \(t-j_2\) |

For each row choose the intersection of its last two columns from the full Fréchet range, with lower endpoint zero in the unrestricted cell. These four choices determine all nonzero mask counts. If their sum is \(h\), then \(b_y\ge h-\mu\). Also \(b_y\ge\mathbf1_{uy\in G}\) and the indicators of \(uz,uy\) in \(G\) sum to at most \(\mu\). The third chord \(vy\) is already specified by the second triple. Only cases with \(b_y<Z\) need testing. Subtract the four path masks and apply (14). The loop `cross_paths` excludes every such case, proving (12). The labels in the log count the retained triple parameters and the four-star diagrams reaching the price test, with repetitions when different parameters have the same counts.

## 6. Propagation to arbitrarily distant vertices

Let \(A_2\) denote exactly layer 2 and, off \(S\cup A_2\), put \(b_2(x)=|S_x\cap A_2|\). We prove
\[
              4 b_y+2 b_2(y)\ge d\qquad(y\text{ in layers }4,5,\ldots).
                                                                        \tag{15}
\]
This uses two different counts. Layer-three vertices lose all the links into \(S\), and vertices in later layers also lose all their links into \(A_2\). Either kind of loss will contribute to the size bound in Section 7.

Take a shortest-path edge \(zy\) from layer 3 to 4 (\(D=0\)) or from layer at least 4 to the next layer (\(D=1\)). Use \(t,s,W,U,P\) for this edge as in Section 1. Put
\[
 X=b_z,\quad Y=b_y,\quad C=W\cap S,\quad c=|C|,\quad
 p=|P\cap S|=X+Y-2c,\quad r=s-c-2.
\]
Among the \(r\) other common vertices let \(j\) belong to \(A_2\) and write \(h=r-j\). The remaining \(h\) have no selected link to \(S\), even if they belong to a different component. The endpoints are outside \(S\cup A_2\).

### Restrictions from a root edge

For \(v\in S\setminus\{u\}\), let \(a\) be the type of \(uv\). If \(w\in S_v\setminus(S\cup A_2)\), the loss at \(uv\) is at least \(M-a-\mu\) on account of \(w\) alone. If \(w\notin S_u\), count the missing eligible links to the common set, at least \(M-a-1-\mu\), and the deficit for \(vw\) at \(v\). If \(w\in S_u\), it is common and has at most \(a+\mu-1\) selected neighbors inside \(S_u\cup S_v\). The charges are disjoint for different \(w\).

Define \(T_k\) as the maximum of \(\mu\) and all \(a+\mu\) for retained types satisfying \(B(a)\ge k(M-a-\mu)\), \(k=1,2\). Each \(v\in C\) has at most \(T_2\) host neighbors outside \(S\), since both \(z,y\) are such neighbors. For \(v\in P\cap S\) use \(T_1\). The root itself has only \(\mu\) outside neighbors.

### Cost of a transition

Throughout this calculation the cost of \(w\in W\) before private misses is \(d-|N_F(w)\cap U|\). This includes its host links outside \(U\) and its unselected host links inside \(U\). Define
\[
 o=(M-T_2-c-p)_+,\qquad O=\max(0,L-c-p,\mu-1-D),
\]
\[
 E=\big[c(2t-p-T_2+2)+j(L-p-O)_+\big]_+ .
\]
The following lower bound on \(D_{zy}\) is used first.
\[
\begin{split}
 D_{\rm base}={}&\max(\mu,X+jD)+\max(\mu,Y+j)+c\max(\mu,2+o)\\
    &+j(1+D+O)+h\mu+p(h+1)+p(j+1-T_1)_++E .                        \tag{16}
\end{split}
\]

Here is the accounting.

* Both endpoints miss \(S\) in \(F\). The \(j\) vertices miss \(y\), and when \(D=1\) also \(z\). Each common vertex in \(S\) misses both endpoints and has at least \(o\) host neighbors in \(S\setminus U\).
* For each of the \(j\) vertices let \(o_w=|S_w\cap(S\setminus U)|\). Its cost is at least \(\max(\mu,1+D+o_w)\), and \(o_w\ge L-c-p\). Hence \(1+D+O\) is available, together with an extra \((o_w-O)_+\). There are at least \((L-p-o_w)_+\) host links from this vertex to \(C\).
* Each of the \(p\) private vertices in \(S\) misses all \(h\) links and its eligible endpoint link in \(F\). It has at most \(T_1-1\) remaining outside slots for the \(j\) vertices.
* Each member of \(C\) has \(2t-p\) eligible private candidates outside \(S\), but it already uses two outside slots at the endpoints and uses further slots on its host links to the \(j\) vertices. Thus the private misses from \(C\) to \(P\setminus S\) number at least
  \[
      \left[c(2t-p-T_2+2)+\sum_w (L-p-o_w)_+\right]_+ .
  \]
  Adding the unused charges \(\sum_w(o_w-O)_+\) gives at least \(E\). In particular we do not assume that every layer-two neighbor in \(S\) lies inside \(U\).

If (16) passes the budget, put
\[
 Q_* = B(t)-D_{\rm base}+E+jO .
\]
Then \(\sum o_w\le Q_*\), since we can omit the last private-miss estimate and use \(1+D+o_w\) at each \(w\). For a private vertex \(v\in P\cap S\), bound its number of selected links into the \(j\) vertices as follows. For \(v=u\) this number is zero. Otherwise, \(v\) hosts one of \(z,y\), already costing \(M-a-\mu\) at \(uv\), and there are at most \(a+\mu-1\) other outside slots. At most \(\mu\) of the \(j\) vertices can belong to \(S_u\). Every linked \(w\) outside \(S_u\) is private at \(uv\) and misses at least
\[
                    d-a-\mu-c-p-o_w
\]
eligible links there, by counting its possible links to \(S_u\cap S_v\). These charges concern separate private vertices. Thus for each possible \(a\) the bound \(a+\mu-1\) can be decreased, when \(g_a=d-a-\mu-c-p>0\), to the minimum with
\[
       \mu+\left\lfloor\frac{B(a)-(M-a-\mu)+Q_*}{g_a}\right\rfloor .
\]
Take the maximum of zero and these bounds over \(a\) with \(B(a)\ge M-a-\mu\), calling it \(R_*\). Replace \(p(j+1-T_1)_+\) in (16) by \(p(j-R_*)_+\), giving \(D_1\).

### Using the private vertices of layer 2

Write \(b\) for their number and \(b_y'\) for their number on the \(y\)-side of \(P\). There are at most \(t-X+c\) slots on the \(z\)-side and \(t-Y+c\) on the \(y\)-side. For \(D=0\) we know \(X\ge Z\). For \(D=1\) the induction hypothesis gives \(4X+2(j+b-b_y')\ge d\). A violation at \(y\) would give \(4Y+2(j+b_y')<d\). Thus define
\[
 b_{\min}=\begin{cases}0&D=0,\\(\lceil(d-4X)/2\rceil-j)_+&D=1,\end{cases}
 \qquad
 b_{y,\max}=\min(t-Y+c,\lfloor(d-1-4Y)/2\rfloor-j).
\]
Require \(b_{\min}\le t-X+c\) and enumerate \(b_{\min}\le b\le t-X+c+b_{y,\max}\). A lower bound on \(b_y'\) is \(b_y^-=(b-(t-X+c))_+\).

Finally add to \(D_1\) the following amount.
\[
\begin{split}
 &\begin{cases}b_y^-&D=0,\\ b&D=1\end{cases}
 +h\min\{b,(Z-\mu)_+\}\\
 &\hspace{10mm}+\big[c(2t-p-b)-E\big]_+
       +c\big[M-c-p-j-b-\max(\mu,2+o)\big]_+ .                     \tag{17}
\end{split}
\]
The first term counts missed eligible links from the relevant endpoints. Each of the \(h\) vertices either belongs to layer 3, costing at least \(Z\) by (12), or has no selected neighbor in \(A_2\), hence misses all \(b\) private links. Members of \(C\) can have selected links outside \(S\) only into layer 2. So their private misses outside \(S\) are at least \(c(2t-p-b)\), and their selected degrees inside \(U\) at most \(c+p-1+j+b\). The last two terms replace lower bounds already used, taking the larger in each instance. In particular \(E\) can include surplus cost at the \(j\) vertices, and the new private bound holds even without this surplus.

The loop `check_layer` takes all retained \(t\), \(0\le Y<d/4\), \(0\le X\le d\), \(c\le\min(X,Y,s-2)\), \(X,Y\le c+t\), \(c+p\le M-\mu\), and \(0\le j\le r\) with \(4Y+2j<d\), subject to the constraints just given. Neither value of \(D\) leaves a tuple within budget. This proves (15) by induction, without a diameter assumption.

## 7. Removing one component with shorter lists

Let \(C_0\) be the \(F\)-component containing \(u\), and \(F_0\) its selected edges. No assertion that \(F\) itself is connected is needed.

### External conflicts

For an edge of \(F_0\), put \(i=|W\setminus C_0|,\ j=|P\setminus C_0|,\ k=i+j\), including vertices isolated in \(F\). Then
\[
 B(t)\ge 2i+j+i(M-k)_++(s-i-2)(k-t)_+
                         +i(2t-j)+(s-i-2)j.                         \tag{18}
\]
The first term counts endpoint deficits. Outside common vertices have at most \(k-1\) selected neighbors in \(U\). Each other inside common vertex has at most \(M+t-k-1\). The last two terms count private misses in both directions, omitting the endpoints. This time we apply the test even if there is no conflict across the cut.

For each retained \(t\), the loop `exterior` in `round2_verify.py` takes \(0\le i\le s-2,\ 0\le j\le2t\) satisfying (18). Every survivor has either \(k\le d/2\) or \(k-t>d/2\). In the second case **both** endpoint stars contain more than \(d/2\) outside vertices. In the first both contain at most \(d/2\). The star of \(u\) has at most \(\mu\le d/2\) outside vertices. Propagating along selected edges excludes the second case throughout \(F_0\).

Let \(a\) be the largest \(\binom i2+ij\) in the first case, using zero if the range is empty. Each edge of \(F_0\) sees at most \(a\) selected edges outside \(F_0\), by (1). Set \(P_0=K-a\). The verifier computes \(a\) anew in each degree. Some values are \(a=1\) at 19, \(2\) at 24, \(3\) at 29, \(5\) at 34, \(7\) at 40, \(9\) at 45, \(12\) at 50, \(15\) at 55 and \(18\) at 65.

### Why the shorter lists suffice

The following statement works independently of the degree range of the computation.

**Short-list lemma.** In a \(d\)-regular host with \(d\ge16\), consider selected edges of types \(1\le t\le\lfloor d/2\rfloor-1\). Let \(a\ge1\) be an integer satisfying
\[
                       5(a-1)<2(d-2).
\]
Any at most \(2(K-a)\) such edges are \((K-a)\)-choosable in the ambient conflict graph. In particular we may take \(a=\lceil 2(d-2)/5\rceil\). The restriction on types is inherited from the original critical set in this application.

**Proof.** By the list consequence of Ohba's theorem it suffices to prove ordinary \((K-a)\)-colorability. Suppose a vertex-minimal obstruction \(H[F']\) inside this set has chromatic number \(k=K-b\), with \(b=a-1\). In this proof use degrees, support and counts for \(F'\). Its order \(m\le 2k-2\) forces a disconnected complement by Gallai. Put \(q=m-K\), so the excess is \(m-k=q+b\ge0\). The upper bound \(h_e\le K+Q\) from the identity of Section 1 holds for any selection of edges. Exactly as in Section 2, the excess outside each factor is at most \(Q+b\), hence \(m-k\le2(Q+b)\). The number \(\ell\) of universal edges satisfies
\[
 \ell\ge k-\lfloor 3(q+b)/2\rfloor\ge k-3(Q+b)>0.
\]
The last inequality follows from \(Q\le d^2/16,\ b<2(d-2)/5,\ d\ge16\). At a universal edge \(m\le K+Q\). Denote by \(L'\) the graph consisting of the universal edges and by \(T'\) its endpoints. In particular,
\[
              K-\ell\le (3q+5b)/2,\qquad m-\ell\le 5(q+b)/2 .
\]

**Case 1. \(q>0\).** The argument of (4) gives support size \(M+r\), \(1\le r\le d/2-1\), \(|T'|=M-p\), \(p\ge1\), and \(q\le rp\). Here the upper bound on \(r\) uses the type of a universal edge. From \(\ell\le\binom{M-p}{2}\),
\[
 p(2d+1-p)\le 3q+5b<3d^2/16+2d-4.
\]
The left side is increasing up to \(p=d\), and at \(d/4\) it already exceeds the right side. Thus \(p<d/4\). Moreover,
\[
 p(d/2+4-p)\le p(2d+1-p-3r)\le5b<2d-4.
\]
On \(4\le p\le d/4\) the first expression is at least \(2d\). Thus \(1\le p\le3\). If \(r\le p\), then \(5b\ge p(2d+1-4p)\ge2d-3\), which is impossible.

It remains that \(r>p\). At most \(((M-p)d-2\ell)/r\le 3p+((2-p)d-4)/r\) members of \(T'\) have deficit at least \(r\) in \(F'\). Let \(v\) count the others. We have \(v\ge d/2-1\) for \(p=1\), using \(r\ge2\), and \(v\ge d-11\) for \(p=2,3\). Either way \(v\ge d/2-3\). The star of each of these low vertices contains \(T'\), by Section 2. No two can support a universal edge, since the union of their stars has size at most \(M+p<M+r\). Therefore
\[
 \binom v2\le\binom{M-p}2-\ell
 <\tfrac12\big[2d-4-p(d/2+4-p)\big]\le 3d/4-7/2 .
\]
But \((d/2-3)(d/2-4)/2>3d/4-7/2\) for \(d\ge16\).

**Case 2. \(q\le0,\ |T'|\le M\).** Since \(K-\ell\le 5b/2<d-2\), we have \(|T'|=M\). Choose a maximal matching of size \(s\) among the pairs missing from the **host** on \(T'\). Among its \(2s\) endpoints at least \(s^2\) pairs are missing from \(L'\). Indeed, each matching pair is missing and for each two matching pairs at least two of the four cross-pairs are missing. Otherwise two disjoint cross-pairs would be universal edges with at least two missing host links between them.

The remaining \(c=M-2s\) vertices form a host clique. At least \(c-1\) further missing \(L'\)-pairs touch that clique. To see this, suppose \(h\) clique vertices are host-adjacent to the whole rest of \(T'\). Their closed stars are all \(T'\), so no edge between them belongs to \(F'\), by positive type. Each of the other \(c-h\) vertices misses a host link outside the clique. This gives at least \(\binom h2+c-h\ge c-1\) distinct missing pairs, none counted on the matching endpoints. Hence
\[
                 K-\ell\ge s^2+c-1=d-1+(s-1)^2,
\]
a contradiction.

**Case 3. \(q\le0,\ |T'|>M\).** Write the support size as \(M+r\), \(r\ge1\). Every support vertex \(v\) misses a vertex \(x\in T'\setminus S_v\). For every universal edge \(xy\) at this \(x\), the support is contained in \(S_x\cup S_y\), while \(N_{F'}(v)\cup\{x\}\subseteq S_x\cap S_y\). Thus \(f'(v)\le d-r\). The slack satisfies
\[
       0\le S_*=(M+r)(d-r)-2m=-2q-r(r+1)\le2b-2<M+r.
\]
Some \(v\) has degree \(d-r\). Choose \(x\) for this \(v\) as above. Equality forces \(S_x\cap S_y=N_{F'}(v)\cup\{x\}\) and \(S_x\cup S_y\) equal to the support for every \(y\in N_{L'}(x)\). Thus all these \(y\) have identical closed stars. They are independent in \(F'\). With \(z=|N_{L'}(x)|\ge1\), each of them has degree at most \(M+r-z\), and \(x\) has degree at most \(z+(m-\ell)\). Necessarily
\[
 -2q-r(r+1)=S_*\ge d-r-z-5(q+b)/2 + z(z-2r-1)_+ .
\]
Since \(z(z-2r-1)_+-z\ge -2r-1\) for integer \(z\), this gives \(5b/2\ge d+r^2-2r-1-q/2\ge d-2\), the final contradiction. This proves the lemma.

For the application, when \(a=0\) use Section 2. Every computed \(a>0\) satisfies the lemma's hypotheses. Thus **any at most \(2P_0\) members of \(F\) are \(P_0\)-choosable**. The loop `critical` in `round2_verify.py` additionally checks these cases numerically. Its redundant check in Case 2 uses high \(L'\)-degrees. With \(A=\lfloor 5b/2\rfloor\), at least \(M-\lfloor 2A/(s+1)\rfloor\) members of \(T'\) have degree at least \(d-s\) in \(L'\). Either they form a host clique or two are host-nonadjacent. In the latter case their common \(L'\)-neighborhood has size at least \(M-2s\) and is a host clique, by universality applied to two distinct common neighbors. As above, a clique of size \(c\) forces at least \(c-1\) missing pairs. The code finds an \(s\) with \(A<d-\max(2s,\lfloor2A/(s+1)\rfloor)\) for each relevant degree through 65. The matching proof avoids this numerical restriction.


### Bounding the number of edges to recolor

We now bound \(2|F_0|\), the sum of selected degrees on \(C_0\). Give \(S\) the cap \(D_0=d-\mu\) per vertex, and the other \(\mu\) members of \(S_u\) the cap \(d\). For each ordinary layer-two vertex use the cap \(d\). A layer-three vertex outside \(S_u\) contributes at most \(d-b_y\le3b_y\) by (12). For each vertex \(y\) of layer at least four outside \(S_u\), all \(b_y+b_2(y)\) links into \(S\cup A_2\) are unselected. In addition, the \(b_2(y)\) links each consume a distinct unit of unused degree at a layer-two vertex, including layer-two vertices in \(S_u\setminus S\). Their cap was \(d\), so we can subtract these units. This leaves at most \(d-b_y-2b_2(y)\le3b_y\) by (15). The bound is valid even for \(b_y=0\).

Distribute the outside contributions among the appearances of (11). An ordinary layer-two vertex with \(b=b_z\) has cost \(d/b\) per appearance. For the rest use cost at most 3 and gain at most \(\mu\). For a multiplier \(\theta\ge0\) and a root-edge type \(t\) let
\[
 C_t=\max\left\{3+\theta\mu,\ \theta(d-t),\
 \max_{L_0\le b\le D_0}\big[d/b+\theta\min(b+\mu,d-t)\big]\right\},
\]
with \(b\) integral and an empty inner range omitted. Then
\[
 2|F_0|\le dM-\mu(D_0+1)
       +D_0\max_t\{t(C_t-\theta D_0/2)-\theta(1+\mu(\mu+1)/2)\}.                     \tag{19}
\]
Indeed \(C_t\) bounds cost plus \(\theta\) times gain. Here we strengthen (11) slightly. In \(2(K-e(S_u))\) each \(v\in N_F(u)\) contributes at least \(a_v\) unused internal slots. The other \(\mu+1\) vertices of \(S_u\), including \(u\), each contribute at least \(\mu\). Thus the total gain is at least \(D_0((B_0+\mu(\mu+1))/2+1)\), and \(B_0=\sum_v a_v\). The function `volume` tests \(\theta=z/(10d)\), \(0\le z\le140\), rounding \(d/b\) **up** to the next multiple of \(1/(10d)\), then rounding the final upper bound down since the degree sum is integral. For every row at least one multiplier gives \(2|F_0|\le4P_0\).

By minimality of \(F\), the rest of \(F\) can be colored with \(K\) colors. At most \(a\) colors are excluded at each member of \(F_0\). These edges have lists of size at least \(P_0\) and there are at most \(2P_0\) of them. The claim extends the coloring, a contradiction. This completes the finite-degree argument.

## 8. An upper bound of \(K+\lfloor d^2/50\rfloor\) in all degrees

The finite argument covers \(d\le55\). To check the general estimate with some overlap, for \(d\ge56\) put
\[
 g=1/50,\qquad \varepsilon=1/d,\qquad \eta=\lfloor gd^2\rfloor+1 .
\]
Start again with a vertex-minimal obstruction to **\(K+\eta-1\)** colors. Use the same regularization and notation. Now \(h_e\ge K+\eta>K+gd^2\). Normalize vertex counts by \(d\) and losses by \(d^2\) in this section. Put
\[
 \lambda=\mu/d,\quad f=1-\lambda,\quad
 \tau=0.468,\quad \rho=0.445,\quad R=3/8,\quad
 \beta(x)=x-2x^2-2g .
\]
All terminating decimals are exact rationals. For \(x=t/d\), (2) gives
\[
 \lambda(1-x)\le D_e/d^2<\beta(x).
\]
The following inequalities are checked by `localConstants` in Lean.
\[
 x<0.457,\qquad x+\lambda<\tau,\qquad
 \lambda<0.16,\qquad \beta(x)<R(1-\tau-x).                         \tag{20}
\]
For instance \((\tau-x)(1-x)-\beta(x)=3x^2-2.468x+0.508>0\). The last inequality is another positive quadratic after subtraction. The bound on \(\lambda\) follows from \(\beta\le0.085\).

### The ball of radius two

Choose \(u,S\) as in Section 4. Let \(A\) be the vertices at \(F\)-distance at most two from \(u\), and let \(\mathcal B\) be the selected edges with at least one endpoint in \(A\). We need two facts about \(A\).

**Overlap.** Every \(z\in A\) satisfies \(|S_z\cap S|/d\ge\rho\). For \(z\in S\) the bound is at least \(1+\varepsilon-\tau\) by (20). For \(z\) in layer two put \(q_0=q/d,\ j_0=j/d,\ c=q_0+j_0\) for a shortest path as in Section 3. Then
\[
    q_0 j_0>2g+\lambda,\qquad |S_z\cap S|/d\ge c-\lambda.           \tag{21}
\]
Suppose \(c-\lambda<\rho\), and put \(H=1-\tau-\rho=0.087\). Use \(T=(\tau-\lambda)d\) in the real version of Section 3. If the chord is present in \(G\), then \(H_*/d\ge H\) and \(m/d\ge H+j_0+\varepsilon\). Equations (7)–(9) give
\[
                2q_0j_0-4g\ge 7H^2/8+j_0 H.                       \tag{22}
\]
If it is absent, \(H_*/d\ge H-\varepsilon>0\) and \(m/d\ge H+j_0\). Apply (9) with normalized threshold \(H-\varepsilon\). The additional term \(2(m+n)/d^2\ge4\varepsilon(H+j_0)\) on the lower-bound side from (8) more than covers the decrease in \(7H^2/8+j_0 H\). Thus (22) holds in either case. This argument is unchanged if the real upper bound \(T\) is not integral.

By (21), \(4(2g+\lambda)<(\rho+\lambda)^2\), so \(\lambda\le0.013\) using \(\lambda<0.16\). But then \(c\le0.458\) and
\[
   2q_0 j_0-j_0 H\le (2\cdot0.458-H)^2/8 < 4g+7H^2/8 .
\]
This contradicts (22). Lean checks the last implication as `overlap445`.

**Neighbors outside the ball.** Each member of \(A\) has at most \(Rd\) host neighbors outside \(A\). For a member of \(S\) we have the stronger bound \(0.16d\). The root has only \(\mu\) slots. At another member \(v\in S\), each outside neighbor costs at least \(M-a_v-\mu\) at \(uv\), as in Section 6. Use \(\beta\le0.085\) and \(0.085/(1-\tau)<0.16\).

For \(z\) in layer two choose a selected edge \(vz\), \(v\in S\), of normalized type \(x\). We have \(|S_v\cap S|\ge1+(1-\tau)d\). Each \(w\in S_z\setminus A\) has no selected neighbor in \(S\). If common at \(vz\), \(w\) has selected degree inside \(U\) at most \(|U\setminus S|-1\), costing at least \(|U\cap S|-xd\). If private, it misses at least \(|W\cap S|-1\) eligible links. Each case costs at least \((1-\tau-x)d\) in disjoint terms of (2). Now use (20).

### A cut inside the root star

This is the new ingredient in both estimates below. Take \(C\subseteq S\) of size \(bd\), and \(D\subseteq S_u\setminus C\). For \(v\in C\) put \(m_v=|D\setminus S_v|/d\) and \(a=|S_u\setminus S_v|/d\). For \(v\ne u\), the number of host edges from \(C\) to \(D\), divided by \(d^2\), is at least
\[
 \begin{split}
  (b-a+m_v-\varepsilon)m_v-\beta(a)
       &\ge \Phi(b,m_v),\\
 \Phi(b,m)&=(b-\varepsilon)m+7m^2/8-m/4-1/8+2g .                  \tag{23}
 \end{split}
\]
For \(v\ne u\), the common part \(S_v\cap C\) has at least \((b-a+m_v)d\) vertices. Every pair from it to \(D\setminus S_v\) is an eligible pair at \(uv\) except the pairs from \(v\) itself. At most \(\beta(a)d^2\) eligible pairs in total are missing from \(F\). Completing the square in \(a\) gives the second inequality. If \(v=u\), then \(m_v=0\) and the lower bound \(\Phi(b,0)<0\) is automatic. Only this last bound will be used for the root. Since \(\Phi\) is convex in \(m\), the same lower bound holds with \(m_v\) replaced by its average over a nonempty \(C\).

### Size of the set to recolor

For \(z\notin S_u\) in layer two take \(C=S_z\cap S\), \(D=S_u\setminus C\), \(b=|C|/d\), and \(m\) the average from (23). The actual normalized host cut size is \(b(1+\varepsilon-b-m)\). Thus
\[
 (2b-\varepsilon-1/4)m+7m^2/8
              \le 1/8-2g+b(1+\varepsilon-b).                      \tag{24}
\]
For each of the \(bd\) appearances of \(z\) the gain in (11), divided by \(d\), plus the normalized type \(a_v/d\) is at most 1. It is also at most \(b+\lambda+m_v\). Indeed the \(a_v\) positions of \(S_u\) missed by \(S_v\) include exactly \(dm_v\) positions in \(D\), and all the rest are in \(C\). So the average of gain divided by \(d\) plus normalized type is at most \(\min(1,b+\lambda+m)\).

An upper bound on \(2|\mathcal B|\) is the selected degree sum on \(A\) plus the number of selected links leaving \(A\). Each layer-two vertex costs at most \((f+R)d\) including those links. Members of \(S\) send no selected links out. Use the cap \(fd\) for the \(M\) vertices of \(S_u\) and an extra \(Rd\) for at most \(\mu\) exceptional layer-two vertices there. Distribute the cost of the ordinary layer-two vertices among their appearances at \((f+R)/b\) each. Use zero cost on all other appearances.

Write \(B=B_0/d^2\), with \(B_0\) as in (11). Let
\[
 P=\max\left\{8,\ \sup_{b,m}
       \big[(f+R)/b+8\min(1,b+\lambda+m)\big]\right\}-4f ,
\]
where \(\rho\le b\le f,\ m\ge0\), (24) holds, and \((b+\lambda)^2\ge8g+4\lambda\) by (21). The number 8 alone handles vertices of zero cost. Summing the appearance bounds and subtracting the gain and normalized-type terms yields
\[
 \begin{split}
 \frac{2|\mathcal B|}{d^2}
 &\le f(1+\varepsilon)+\lambda R
          +BP-8B^2/f-8fg\\
 &\le f(1+\varepsilon)+\lambda R+ f(P^2/32-8g).                  \tag{25}
 \end{split}
\]
In detail, the gains divided by \(d\) sum to at least \(fd^2(B/2+g)\). The normalized types sum with multiplicity to \(\sum_v a_v^2/d\ge B^2d^2/f\) by Cauchy–Schwarz. The last line maximizes the quadratic in \(B\).

The calculation `vol` in `round2_global.py` proves
\[
                  f(P^2-256g)+32(\lambda R-1-\lambda)<0 .          \tag{26}
\]
This suffices for \(2|\mathcal B|\le 2dM\), so \(|\mathcal B|\le2K\). To verify (26), partition \(\lambda\in[0,0.16]\) and \(b\in[\rho,1-\lambda]\) into closed rectangles of side \(0.001\) allowing the final rectangle to extend past the bound on \(b\). Use \(\varepsilon\le1/56\). The quadratic in (24) is increasing for \(m\ge0\). With a lower bound \(A\) on its linear coefficient and an upper bound \(B'\) on the right side, use the upper root
\[
       m\le 2\big(\sqrt{4A^2+14B'}-2A\big)/7.
\]
The code rounds this root upwards using integer square root. It uses upper bounds for both positive factors in \(f(P^2-256g)\), and the lower endpoint of \(\lambda\) in \(\lambda(R-1)\). The checks cover the maximum over \(b,m\) because \(P>0\) and the right-hand side of the tested expression increases with \(P\).

### External conflicts

For \(e\in\mathcal B\) fix its endpoint in \(A\). Let \(x=t/d\) and define
\[
 i=|W\setminus A|/d,\quad j=|P\setminus A|/d,\quad
 r=|W\cap S|/d,\quad p=|P\cap S|/d,\quad w=r+p .
\]
Here \(P\) again denotes the private set of (1). Every selected conflict outside \(\mathcal B\) has both endpoints outside \(A\), one common and the other in the union. Their number divided by \(d^2\) is bounded by
\[
                         i((i-\varepsilon)/2+j).                  \tag{27}
\]
If both endpoints of \(e\) are in \(S\), their outside-neighbor bounds give \(2i+j\le0.32\). Then (27) is at most \(0.32^2/6<g\). Otherwise \(e\) has a layer-two endpoint. Indeed any selected neighbor of \(S\) lies in \(A\). Use this layer-two endpoint in (21). We may assume \(i\ge\varepsilon\). We have
\[
 \begin{gathered}
 i\le R,\quad r+i\le1+\varepsilon-x,\quad p+j\le2x,\quad
 r\ge \rho-x,\quad w\ge\rho,\quad w\le1+\varepsilon-\lambda,\\
              (w+\lambda)^2\ge8g+4\lambda .                        \tag{28}
 \end{gathered}
\]
The bound on \(r\) holds because at most \(xd\) members of the layer-two endpoint's star are private.

Let \(E=0\) when \(w<1+\varepsilon-\tau\), and \(E=\varepsilon\) otherwise. In the former case neither endpoint lies in \(S\). Define the normalized loss on common vertices of \(S\) alone by
\[
        O=\frac1{d^2}\sum_{v\in W\cap S}\big(d-|N_F(v)\cap U|\big).
\]
The following inequalities apply.
\[
\begin{split}
 O&\ge r\max(0,1+\varepsilon-\tau-w,i+j-x),\\
 O&\le \beta(x)-i(w-x)_+
       -p\max(0,i-\varepsilon,1-x-r-\tau)\\
   &\hspace{14mm}-\max\big\{j(r-E)_+,\ (r-2E)_+(2x-p-\tau)_+\big\}. \tag{29}
\end{split}
\]
For the first line each common vertex in \(S\) has at least \((1+\varepsilon-\tau)d\) positions of its star in \(S\). Also it has no selected link to a vertex outside \(A\). For the remaining lines use three disjoint costs in addition to \(O\).

* Each common vertex outside \(A\) has no selected neighbor in \(S\), so it costs at least \((w-x)d\) in deficit and outgoing links.
* Each private vertex in \(S\) misses links to the \(id\) outside common vertices, with at most one ineligible pair. It also has at least \((1-x-r)d\) eligible candidates among common vertices outside \(S\), and at most \(\tau d\) host neighbors outside \(S\).
* Each private vertex outside \(A\) misses all links to common vertices in \(S\), with at most one ineligible pair when there is an endpoint in \(S\). Alternatively, every common vertex in \(S\) other than the endpoints misses at least \((2x-p-\tau)d\) private links outside \(S\). Use the larger count.

For \(r>0\) apply (23) with \(C=W\cap S,\ D=S\setminus U\). The host cut from \(C\) to \(D\) costs at most \(O\), since **every** host link leaving \(U\) at a common vertex is counted. Thus some \(v\in C\) satisfies
\[
  0\le m_v\le0.457,\qquad
  m_v\ge1+\varepsilon-\lambda-w-O/r,\qquad O\ge\Phi(r,m_v).         \tag{30}
\]
This uses a vertex with at most the average number of host links into \(D\). The cap \(0.457\) comes from its own root edge, or \(m_v=0\) at the root. The inequality uses \(|S\setminus U|/d=1+\varepsilon-\lambda-w\).

### Exact arithmetic for (27)

The script `round2_global.py` excludes \(i((i-\varepsilon)/2+j)>g\) under (28)–(30).

* For \(56\le d\le74\), `integer` uses unnormalized integer sizes. Replace the excess \(gd^2\) by \(\eta\) in the loss budget, in (23) and in the two-step inequality \((wd+\mu)^2\ge8\eta+4M\mu\). For fixed \(di\), it suffices to take the **least** nonnegative integer \(dj\) making (27) too large. Increasing \(j\) can only tighten the conditions. The code uses the largest possible \(\mu\) allowed by the two-step inequality at the chosen \(wd\) to give a lower bound on \(dm_v\). The row in (30) has integer \(dm_v\), so rounding its lower bound upwards is valid.
* For \(d\ge75\), `verify` covers the closed box in \((x,i,r,w,\varepsilon)\) with lower endpoints \(0,0,0,\rho,0\) and upper endpoints \(0.457,R,1+1/75,1+1/75,1/75\), rounded outwards. It recursively bisects the longest side using a grid of \(N=10^6\) units, retaining both halves including the splitting point. The intervals stand for **all real numbers** between the endpoints. They are discarded only by a necessary inequality. The grid gives a unit for outward rounding and an unresolved box of width at most one unit would cause failure.
* More explicitly, on a box the script tightens \(r\) using (28), then bounds \(p=w-r\) and \(j\ge\max(0,g/i-(i-\varepsilon)/2)\), using the upper endpoint of \(i\) for the latter. The maximum of the budget on the interval for \(x\) is attained at \(1/4\) clamped to that interval. Subtract lower bounds on the three costs in (29) to obtain an upper bound for \(O\), and compare to its lower bound. An upper bound on \(\lambda\) is
  \[
       \min\{0.16,\ 2-w-\sqrt{4-4w+8g}\},
  \]
  evaluated at the upper endpoint of \(w\), by (28). This function is increasing over the range used. For a positive lower endpoint of \(r\), (30) now gives a lower bound on \(m_v\). To test the last inequality use that lower bound, the lower endpoint of \(r\) and upper endpoint of \(\varepsilon\). This is valid even if the quadratic is not everywhere increasing. Its value at zero is negative, so if it already exceeds the nonnegative upper allowance for \(O\) at the lower bound on \(m_v\), it exceeds the allowance for every larger argument. The same reasoning applies to the integer calculation. No decimal floating-point comparisons are involved.

Now color \(F\setminus\mathcal B\) by minimality. At each edge of \(\mathcal B\) at most \(\lfloor gd^2\rfloor\) colors are forbidden, leaving lists of size at least \(K\). Equation (25) and the list consequence of Section 2 extend the coloring. This contradiction proves the claimed all-degree upper bound.

