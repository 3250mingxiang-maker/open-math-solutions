# A uniform bound for proper edge colorings with rainbow diamonds

**Proved in Lean 4.** Conjecture 1.4 of [Runze Wang, *Proper edge coloring with rainbow diamonds*](https://arxiv.org/abs/2606.06831) holds for every finite simple graph. The [complete formal proof](solution.lean) uses the definitions and statement in [original.lean](original.lean). Section 10 gives reproduction commands for the proof, the two quadratic certificates and the covering by rational rectangles.

**Theorem.** For every finite simple graph \(G\) of maximum degree \(d\),
\[
                  \chi'_D(G)\le K:=\binom{d+1}{2}.
\]
Equality holds for \(K_{d+1}\). More generally, even if each edge is given its own list of \(K\) colors, a D-coloring respecting every list exists. See [Section 9](#9-allowing-different-lists-at-every-edge) and [list_coloring.lean](list_coloring.lean).

### Plan

Make a conflict graph with one vertex for each edge of the host, joining edges that need distinct colors. In a minimal obstruction select the original edges corresponding to its vertices. The resulting graph \(F\) can have several components even when the obstruction is connected. The proof removes the component containing a vertex of maximum selected degree.

* The overlap of closed neighborhoods along a three-edge path bounds the loss of selected degree in distance layer 3. This makes it possible to weight the first three layers and pass a single inequality along every selected edge, however far it is from the root.
* A boundary count then bounds the **number of edges** in the component. This is where the two-step overlap, the loss in layer 3, the links from later layers back into the first two, and a cut inside the root neighborhood are used together.
* A separate cut estimate bounds the number of forbidden colors **per edge**. We group the edges into singletons and pairs of nonconflicting edges. When we need almost \(K\) groups, matching theory forces a dense set of edges. Its endpoints define a small cut, which bounds the **total** number of forbidden colors. We can then assign distinct permissible colors to the groups.

Section 7 derives the required form of the Tutte–Berge matching formula from [Tutte’s perfect matching theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Tutte.html#SimpleGraph.tutte).

## 1. Conflicts and a budget for missing links

Two distinct edges conflict if they meet or if, on their four distinct endpoints, at least three of the four possible cross-edges are present. Write \(H\) for this graph on the edges of \(G\). For disjoint edges the three links are exactly what is needed for the edges to occur opposite one another in a diamond, possibly with the sixth edge present. In the notation of [original.lean](original.lean), the opposite pairs are \(ax,by\) and \(ay,bx\). Every other pair meets. Thus a proper \(k\)-coloring of \(H\) is precisely a D-coloring into \(\mathrm{Fin}\ k\). The finite graph admits a coloring by distinct labels, including the empty coloring if \(d=0\). A \(K\)-coloring therefore suffices for the stated natural-number infimum. In a complete graph all pairs of distinct edges conflict.

Suppose the conclusion fails, take \(d>0\), and set \(M=d+1\). Choose an inclusion-minimal \(F\subseteq E(G)\) with \(\chi(H[F])>K\). This graph is vertex-\((K+1)\)-critical and has minimum degree at least \(K\). Also use \(F\) for the graph of selected edges on the original vertices. All tests of adjacency for a diamond take place in the host \(G\).

We may assume the host is \(d\)-regular. Take two disjoint copies, join corresponding vertices of degree less than \(d\), and iterate at most \(d\) times. The old vertex set induces the old graph at each step. Keep \(F\) in a single copy. This preserves every conflict in \(H[F]\) and creates none there.

Put \(S_x=N_G[x]\), \(f_x=d_F(x)\), \(\delta_x=d-f_x\), and \(\mu=\min_x\delta_x\). For disjoint sets, let \(e(A,B)\) count selected edges between them, and let \(e(A)\) count selected edges inside \(A\). For \(uv\in F\) define
\[
 W=S_u\cap S_v,\quad U=S_u\cup S_v,\quad P=U\setminus W,\quad
 t=|S_u\setminus S_v|,\qquad |W|=M-t,\quad |P|=2t.
\]
Both endpoints lie in \(W\). The closed conflict count, including \(uv\), is
\[
             h_{uv}=e(W)+e(W,P)\ge K+1.                       \tag{1}
\]
Indeed one endpoint of a counted edge must belong to both stars and the other to their union. Equivalently the total number of memberships of the two endpoints in the two stars must be at least three.

Use the following loss, which counts **all** missing \(W,P\) pairs, even the \(2t\) pairs forced absent by the two endpoints.
\[
 \Lambda_{uv}
  =\sum_{x\in W}(d-|N_F(x)\cap U|)+|W|\,|P|-e(W,P).
\]
The first summand at \(x\) counts all its host neighbors outside \(U\) and every unselected host link inside \(U\). Summing the degrees into \(U\) gives
\[
 \begin{aligned}
  2(h_{uv}-K)&=t(d-2t)-(\Lambda_{uv}-2t),\\
  \mu(M-t)&\le\Lambda_{uv}-2t\le t(d-2t)-2,\\
  \Lambda_{uv}&\le t(M-2t)+t-2\le t(M-15t/8).
 \end{aligned}                                                   \tag{2}
\]
The final step uses \((t-4)^2\ge0\). In particular \(\Lambda_{uv}\le 2M^2/15\). For **any** selected subset and an edge of it, the identity also gives \(h_{uv}\le K+Q\), \(Q=\lfloor d^2/16\rfloor\), using \(\Lambda_{uv}\ge 2t\).

We have \(0<t<d/2\) by (2), so \(1\le t\le T:=(d-1)/2\) by integrality. Moreover \(d\ge4\) since \(1\le Q\). We will also use
\[
               \mu/d\le 43/250,\qquad (t+\mu)/d\le67/125.          \tag{3}
\]
Writing \(a=t/d\), (2) gives \((\mu/d)(1-a)\le a(1-2a)\). For \(l=43/250,\ \tau=67/125\) both \(l(1-a)-a(1-2a)\) and \((\tau-a)(1-a)-a(1-2a)\) have positive leading coefficients and negative discriminants.

## 2. Two steps force overlap

For a path \(u,v,z\) of two selected edges put \(c=|S_u\cap S_z|\). We need
\[
 c\ge (161/500)M,\qquad
 c^2\ge4(M\mu+2).                           \tag{4}
\]
The arguments allow a chord of either kind, selected or unselected.

Partition \(S_v\) into \(I,X_*,Y_*,D\), according as a vertex belongs to both \(S_u,S_z\), just the first, just the second, or neither. Put \(J=(S_u\cap S_z)\setminus S_v,\ q=|I|,\ j=|J|\), so \(c=q+j\). In (1) for \(uv\) the internal count on \(S_v\) is \(e(S_v)-e(Y_*\cup D)\). The boundary edges it counts have both ends in \(S_u\). Use the corresponding formula for \(vz\). The two boundary counts overlap in precisely the links from \(I\) to \(J\). Denote by \(Z_0\) the number of boundary edges counted by neither. Since the boundary has size \(Md-\sum_{x\in S_v}\delta_x-2e(S_v)\),
\[
 qj\ge e(I,J)\ge 2+\sum_{x\in S_v}\delta_x+
                 e(X_*\cup D)+e(Y_*\cup D)+Z_0 .                 \tag{5}
\]
This proves the second bound of (4).

Let \(\sigma=1\) if \(uz\notin G\), and \(0\) otherwise. Remove \(u,z\) from \(X_*,Y_*\) wherever they occur to give \(X,Y\), each side losing \(\sigma\) vertices. Write \(m,n\) for their sizes in increasing order. When \(\sigma=1\), pay for the \(m+n\) host links from \(u\) to \(X\) and \(z\) to \(Y\) using the appropriate internal count in (5) or the endpoint deficit. Set \(B=qj-2-\sigma(m+n)\).

For \(x\in X\) put
\[
 B_X=(S_u\setminus X)\cup Y,\qquad p_x=d-|N_F(x)\cap B_X|.
\]
For \(y\in Y\) exchange \(X,u\) with \(Y,z\). We have
\[
 p_x\le\delta_x+|N_F(x)\cap(X\cup D)|+|N_F(x)\setminus(S_v\cup S_u)|.
\]
Indeed \(z\) cannot be a neighbor of \(x\). Every neighbor in \(S_v\) outside \(B_X\) belongs to \(X\cup D\), and every neighbor outside \(S_v\) but in \(S_u\) is in \(B_X\). The last term is charged to \(Z_0\) since \(x\notin S_z\). The displayed bound uses none of the charges reserved for the removed roots. Each other item of (5) is used at most twice. Hence \(\sum_{x\in X\cup Y} p_x\le 2B\).

Two facts about the sides will be useful.

1. A vertex on a side of size \(s\) has at least \(s-1-p_x\) selected neighbors on the other side. Of the \(d-p_x\) selected neighbors in its good set, at most \(M-s\) are in its own end star outside its side.
2. For every selected link \(xy\) between the sides,
   \[
                p_x+p_y\ge M-T-c-2\sigma .
   \]
   Indeed \(|S_x\cap S_y|\ge M-T\) and \(|S_x\setminus B_X|\le 1+p_x\), with the same bound for \(y\). Also \(B_X\cap B_Y\subseteq S_u\cap S_z\). Neither root is common to \(x,y\), so when \(\sigma=0\) both roots can be excluded from this last intersection. Thus \(|S_x\cap S_y|\le 2+p_x+p_y+c-2(1-\sigma)\).

Assume \(c\le(161/500)M\), and let \(H_0=M/2-c,\ H=H_0-\sigma\). We have \(H>0\) since \(c^2\ge8\) and thus \(M\ge9\). Since \(M-T=M/2+1\), the bound in fact 2 is at least \(H\), and \(m\ge M-T-q-\sigma\ge H+j+1\). At a vertex of minimum cost \(r\), at least \((m-1-r)_+\) neighbors have cost at least \(H-r\), where \(x_+=\max(x,0)\). Thus
\[
 2B\ge(m+n)r+(m-1-r)_+(H-2r)_+
           \ge 7H^2/8+jH .                                      \tag{6}
\]
For \(2r\ge H\) use the first term alone. Otherwise expand, use \(n\ge m\), \(m-1\ge H+j\) and \(2r^2-Hr\ge-H^2/8\).

When \(\sigma=1\), restoring \(2(m+n)\ge4(H_0+j)\) covers the reduction \(7(2H_0-1)/8+j\) from replacing \(H_0\) by \(H\). It follows that
\[
    7H_0^2/8\le (2c-H_0)j-2j^2\le (2c-H_0)^2/8 .
\]
The first inequality requires \(2c-H_0>0\). But \(2c-H_0\le(233/500)M\) and \(H_0\ge(89/500)M\), with \(233^2<7\cdot89^2\). This proves (4).

## 3. A three-edge path

For every selected path \(v_0,v_1,v_2,v_3\) we claim
\[
                     |S_{v_0}\cap S_{v_3}|>M/4+\mu .             \tag{7}
\]
Here is the first small quadratic certificate. We give its entire interpretation so that the only computational step is checking signs of rational coefficients.

Label each vertex in the union of the four closed stars by the nonzero mask \(i\in\{1,\ldots,15\}\) of its memberships, starting with bit 0. Write \(n_i\) for the counts, \(N(a)=\sum_{i:\ i\mathbin{\&}a=a}n_i\) for the number containing every bit of mask \(a\), and \(c=N(9)\). In particular \(N(2^k)=M\) for \(0\le k<4\). Suppose \(c\le M/4+\mu\).

Let \(F_{ij}\) count **oriented** selected edges from mask \(i\) to mask \(j\). Edges with a zero mask cannot contribute to (1). With \(I_k(i,j)\) the indicator of at least three memberships in positions \(k,k+1\) across the two masks,
\[
 \sum_{ij} I_k(i,j)F_{ij}=2h_{v_kv_{k+1}}\ge Md+2.
\]
We have \(F_{ij}=F_{ji}\), \(F_{ij}\le n_i(n_j-[i=j])\), and row sums at most both \(dn_i\) and \((d+M/4-c)n_i\), the latter since \(d+M/4-c\ge d-\mu\).

Use the nonnegative tables \(\gamma,\alpha,\beta\) named `WEIGHTS`, `BASE`, `RESERVED` in [quadratic_certificates.py](quadratic_certificates.py). Each entry in that file's tables is divided by \(10^5\). With \(\sum\gamma_k=1\), set
\[
 R_{ij}=\left(\sum_{k=0}^2\gamma_k I_k(i,j)
       -(\alpha_i+\beta_i+\alpha_j+\beta_j)/2\right)_+ .
\]
By the two row bounds, symmetry, and the pair capacity,
\[
 Md+2\le d\,\alpha\cdot n+(d+M/4-c)\,\beta\cdot n+
                      \sum_{ij}R_{ij}n_i(n_j-[i=j]).              \tag{8}
\]

The function `path_gap` certifies that the left side of (8) is strictly larger than the right. Homogenize in \(x=(n_1,\ldots,n_{15},u)\) with \(u=1\). Put \(M=\sum_{k=0}^3N(2^k)/4\), \(d=M-u\), replace the constant 2 by \(2u^2\) and the diagonal subtraction by \([i=j]u\). From the left side of (8) minus the right side subtract

* the two products of \((N(5\cdot2^k)-(161/500)M)\) with the corresponding nonnegative `TWO_STEP` row dotted with \(x\), for \(k=0,1\),
* the four products of \(N(2^k)-M\) with the `STAR` rows dotted with \(x\), and
* the squares of the `PATH_SQUARES` rows dotted with \(x\).

These subtractions are nonnegative by (4), the star equalities and the signs of squares. The resulting homogeneous quadratic has **all 136 coefficients strictly positive**, the least being \(2352253/5000000000\). Thus (8) is impossible, proving (7).

## 4. A weighted cut controls every layer

Choose \(u\) with \(\delta_u=\mu\), and write \(C_0\) for its component in \(F\), \(F_0=E(F[C_0])\). This is a nontrivial component since \(F\ne\varnothing\). Partition **all** host vertices into four sets by their selected distance from \(u\).
\[
 S=N_F[u],\qquad V_2=\{\text{distance 2}\},\qquad
 C=\{\text{distance 3}\},\qquad R=\{\text{all remaining vertices}\}.
\]
Thus \(R\) includes layer 4, every later layer and all other components. Put \(A=S\cup V_2\) and \(b_z=|S_z\cap S|\). For \(z\in V_2\), (4) gives
\[
 b_z+\mu\ge\max\{(161/500)M,\,2\sqrt{M\mu+2}\},\qquad
 b_z\ge(59/200)M .                                               \tag{9}
\]
Indeed, with \(p=\mu/M\), the minimum of \(\max(a,2\sqrt p)-p\) on \([0,1]\) is \(a-a^2/4\) for \(a=161/500\). For \(y\in C\), (7) gives \(b_y>M/4\). All the \(b_y\) links are unselected, so \(\delta_y>M/4\). There are no selected links from \(S\) to \(C\cup R\), or from \(A\) to \(R\).

Give weights \(1,1,1/2,0\) to \(S,V_2,C,R\), respectively. Let \(\omega(B)=|B\cap A|+|B\cap C|/2\). We claim
\[
                     \omega(S_y)>3M/5\qquad (y\in C_0).           \tag{10}
\]
This holds at \(u\) by (3) and \(|S|=M-\mu\). If it fails, some selected edge, oriented from its high end to its low end, has star weights on opposite sides of \(3M/5\).

At this edge let \(w,p,q\) be the four counts in the order \(S,V_2,C,R\) on \(W\), the first private side, and the second private side, respectively. Write \(w=(s,v,c,r)\) and \(p+q=(a,b,j,k)\). The two private sides each have size \(t\). The following bound counts both common vertices and missing private pairs in (2).
\[
 \Lambda\ \ge\ s(j+k)+v\big((59/200)M-s-a+k\big)
                  +c(M/4+a)+r(s+v+2a+2b-t).                    \tag{11}
\]
For a common vertex, its first charge in \(\Lambda\) is \(M-|N_F[x]\cap U|\).

* In \(S\) count just the \(j+k\) private misses.
* In \(V_2\) use (9). At most \(s+a\) members of \(S\) are inside \(U\). Count the other host links into \(S\) in the first charge and add \(k\) private misses.
* In \(C\) the first charge includes the deficit of at least \(M/4\). Add \(a\) private misses.
* In \(R\) no selected neighbor lies in \(A\). Since \(|U|=M+t\), the first charge is at least \(s+v+a+b-t\). Add \(a+b\) private misses.

For the second certificate let \(x=(w,p,q)\), using \(|p|\) for the sum of its four entries, and likewise for the other vectors. Set
\[
 t=(|p|+|q|)/2,\qquad M=|w|+t,\qquad
 L=\omega(w+p)-3M/5,\qquad D=3M/5-\omega(w+q),
\]
where \(\omega\) acts on counts with the stated weights. Both \(L,D\) are nonnegative for a crossing. The function `cut_gap` starts with the right side of (11) minus \(t(M-15t/8)\). It subtracts

* \(L,D\) times the corresponding nonnegative `CROSS` rows dotted with \((x,L,D)\),
* \(|p|-|q|\) times the `BALANCE` row dotted with \(x\), and
* the squares of the `CUT_SQUARES` rows dotted with \(x\).

All subtracted terms are nonnegative, the balance term being zero. The remaining form has **all 78 coefficients strictly positive**, with minimum \(1595119/10000000000\). This contradicts (2) since \(x\ne0\), and proves (10).

### Paying for the distant vertices

For \(y\in R\cap C_0\) put \(a_y=|S_y\cap A|,\ c_y=|S_y\cap C|\) and \(l_y=|N_F(y)\cap C|\). Equation (10) gives \(2a_y+c_y>6M/5\), hence \(c_y\le4M/5\) since \(a_y+c_y\le M\). Consequently
\[
              f_y\le d-a_y-c_y+l_y\le a_y+3l_y/4 .
\]
Indeed \(d-2a_y-c_y\le -M/5\le -c_y/4\le-l_y/4\).

The \(a_y\) host links are unselected, so they use distinct units of deficit at \(A\). The same is true of the \(b_z\) links for \(z\in C\). Also \(\sum l_y\le\sum_{z\in C} f_z\). Summing selected degrees now gives
\[
 \begin{aligned}
  2|F_0|
   &\le d|A|+\sum_{z\in C}\big[7(d-b_z)/4-b_z\big]\\
   &\le dM+\mu d/16+d|V_2\setminus S_u|
                  +(17/4)\sum_{z\in C\setminus S_u} b_z.
 \end{aligned}                                                     \tag{12}
\]
For the last line, the bracket is at most both \(17d/16\) and \(17b_z/4\), by \(b_z\ge M/4\). There are at most \(\mu\) members of \(C\) in \(S_u\), since \(S\subseteq S_u\) and \(|S_u\setminus S|=\mu\).

## 5. The size of the component

We prove
\[
      2|F_0|<2dM-d^2/20,\qquad
      |F_0|< 2(K-2a_0),\qquad a_0=\lfloor d^2/160\rfloor .        \tag{13}
\]
Normalize vertex counts by \(d\) in this section. Let
\[
 \lambda=\mu/d,\qquad f=1-\lambda,\qquad \varepsilon=1/d .
\]
For \(v\in N_F(u)\) put \(D_v=S_v\setminus S_u\), \(a_v=|D_v|/d\). Call each pair \(v,z\) with \(z\in D_v\) an appearance. Each \(z\notin S_u\) appears \(b_z\) times, since it misses \(u\). Define
\[
 B=\sum_v |D_v|/d^2,\qquad
 g_{vz}=|N_F(z)\cap S_v\cap S_u|/d .
\]
By (1), \(h_{uv}\le e(S_u)+d\sum_{z\in D_v} g_{vz}\). In \(2(K-e(S_u))\) each \(v\in N_F(u)\) contributes at least \(|D_v|\) unused internal slots. The other \(\mu+1\) members of \(S_u\) each contribute at least \(\mu\). Sum the bound for \(h_{uv}\) over the \(fd\) choices of \(v\), and use Cauchy–Schwarz on the sizes of \(D_v\). This gives
\[
 \frac{\sum_{v,z} g_{vz}}{d^2}
   \ge f\big(B/2+\lambda(\lambda+\varepsilon)/2+\varepsilon^2\big),
 \qquad
 \frac{\sum_{v,z}a_v}{d^2}=\frac{\sum_v a_v^2}{d}\ge B^2/f.      \tag{14}
\]

### The cut within the root star

Distribute the last two terms of (12) among the appearances. Give each appearance of \(z\in V_2\setminus S_u\) cost \(1/b\), where \(b=b_z/d\). Give every other appearance cost \(17/4\), which overcounts harmlessly. In the latter case \(z\) has no selected link to \(S\), so \(g_{vz}\le\lambda\) and \(g_{vz}+a_v\le67/125\) by (3).

For \(z\in V_2\setminus S_u\) use \(X=S_z\cap S,\ Y=S_u\setminus X\) and \(m_v=|Y\setminus S_v|/d\) for \(v\in X\). All such \(v\) are selected neighbors of \(u\) because \(z\) misses \(u\). The \(a_v d\) positions of \(S_u\) missed by \(S_v\) include \((a_v-m_v)d\) positions in \(X\). Also \(z\) misses \(u\) in the common set of \(uv\). Hence
\[
                   g_{vz}+a_v\le \min(1,b+\lambda+m_v).
\]
To constrain \(m_v\), consider host links from \(X\) to \(Y\). The set \(X\cap S_v\) has \((b-a_v+m_v)d\) members. All pairs from there to \(Y\setminus S_v\) are common-private pairs for \(uv\). Except for those at \(v\), none are among the \(2t\) forced misses in (2). In (2) the first slot charges alone already cost at least \(\mu(M-a_v d)\ge\lambda d^2/2\), separately from the private misses. Thus the host cut divided by \(d^2\) is at least
\[
 \begin{aligned}
 &(b-a_v+m_v-\varepsilon)m_v-a_v(1-2a_v)+2\varepsilon^2+\lambda/2\\
 &\hspace{6mm}\ge (b-\varepsilon)m_v+7m_v^2/8-m_v/4-1/8+2\varepsilon^2+\lambda/2 .
 \end{aligned}
\]
The difference is \(2(a_v-(1+m_v)/4)^2\). With \(m\) the mean of the \(m_v\), convexity gives the same lower bound at \(m\). The actual normalized cut is \(b(1+\varepsilon-b-m)\). From this and (9),
\[
 \begin{aligned}
  &(2b-\varepsilon-1/4)m+7m^2/8
             \le 1/8-2\varepsilon^2-\lambda/2+b(1+\varepsilon-b),\\
  &b+\lambda\ge\max\{(161/500)(1+\varepsilon),
                          2\sqrt{\lambda(1+\varepsilon)+2\varepsilon^2}\}.
 \end{aligned}                                                     \tag{15}
\]

### Summing the appearances

Here is the numerical claim, verified below for the whole rectangle \(0\le\lambda\le43/250,\ 0\le\varepsilon\le1/4\). There are numbers \(\theta>0,H\) depending only on this parameter pair, with \(H\ge\theta+1\), such that for all \(b>0,\ m\ge0\) satisfying (15),
\[
 \begin{aligned}
 &H\ge17/4+(67/125)\theta,\qquad
 H\ge 1/b+\theta\min(1,b+\lambda+m),\\
 &\frac{\lambda}{16}+f\left(
   \frac{(H-\theta f/2)^2}{4\theta}
       -\theta\big(\lambda(\lambda+\varepsilon)/2+\varepsilon^2\big)\right)
 < 19/20+\varepsilon .
 \end{aligned}                                                     \tag{16}
\]
So, averaged separately over the appearances of any given \(z\), cost plus \(\theta(g_{vz}+a_v)\) is at most \(H\). Use (12) and (14) and complete the square in \(B\).
\[
 \begin{aligned}
 \frac{2|F_0|}{d^2}\le{}&1+\varepsilon+\lambda/16
          +(H-\theta f/2)B-\theta B^2/f\\
        &\quad-\theta f\big(\lambda(\lambda+\varepsilon)/2+\varepsilon^2\big)
          < 2+2\varepsilon-1/20 .
 \end{aligned}
\]
This proves (13).

### Rational verification of (16)

The functions `volume` and `volume_box` in [verify_uniform.py](verify_uniform.py) use \(\theta=17/2,6\) on the respective closed \(\lambda\)-intervals cut out by \(0,1/25,43/250\). They bisect closed rectangles with both children including the midpoint. For each rectangle \([l,L]\times[e,E]\) they use a rational \(H\) obtained by rounding the square root in
\[
  \theta(1-L)/2+
  \sqrt{4\theta\left(
     (19/20+e-l/16)/(1-l)+\theta(l(l+e)/2+e^2)\right)}
\]
down to a multiple of \(10^{-6}\) and subtracting one further \(10^{-6}\). The radicand is increasing in the two lower endpoints. This choice, with \(H\ge\theta+1\) tested, implies the last inequality of (16). The first is tested directly.

For the other inequality use the lower bound
\[
 b_0=\max\{(161/500)(1+e),2\sqrt{l(1+e)+2e^2}\}-L,
\]
again rounding the square root down. Check \(b_0>0,\ 2b_0\ge E+1/4\). For \(b\ge b_1=1/(H-\theta)\) the bound is immediate. On \([b_0,b_1]\), if nonempty, put \(U=b((H-1/b)/\theta-b-L)\). It suffices to check
\[
 \begin{aligned}
 U&\ge0,\\
 U(7U/8+2b^2-(E+1/4)b)
     &\ge b^2(1/8-2e^2-l/2+(1+E)b-b^2).
 \end{aligned}                                                     \tag{17}
\]
Indeed (15) with the relaxed endpoints \(E,e\) now yields \(m\le U/b\) by monotonicity in \(m\). Substitute \(b=(b_0+b_1 x)/(1+x)\) and clear the denominators \((1+x)^2,(1+x)^4\) respectively. Nonnegativity of **every coefficient** suffices for the whole interval, including the upper endpoint by the leading coefficient. The verifier succeeds on 120 rectangles, with 82 and 38 accepted for the respective multipliers. A failed test causes further subdivision or failure of the script. There is no acceptance by small box size.

## 6. Small cuts and the number of outside conflicts

We first give a propagation rule for **any** cut of the host. At a selected edge, divide vertex counts by \(M\) and write \(\tau=t/M\). On one side of a cut let the normalized numbers in \(W,P\) be \(x,y\), with \(k=x+y\). The other side has \(s=1-\tau-x\) in \(W\). If \(B\) selected edges cross the cut, then
\[
 \frac{\Lambda}{M^2}\ge
 x(1-k)_+ +s(k-\tau)_+ + x(2\tau-y)+s y -2B/M^2.                \tag{18}
\]
With no selected links across the cut, the first two terms follow by counting the slots on the same side in \(U\). The next two count the common-private pairs across the cut. A selected crossing link between common vertices can reduce two slot charges. A selected crossing link from a common to a private vertex can reduce a slot charge and a pair charge. Every other crossing link reduces the bound by at most two as well.

**Propagation rule.** If \(B\le d^2/10\), the two closed stars at any selected edge cannot have at least half their vertices on opposite sides. Indeed choose the side with \(x\le s\). Then \(1/2\le k\le1/2+\tau\). For fixed \(x,\tau\) the first four terms of (18) are increasing in \(k\) in the weak sense, with slope \(2(s-x)\). At \(k=1/2\) their value is
\[
        x(2\tau+x)+s^2
       =1/2-\tau^2+2(x+\tau-1/2)^2\ge1/4 .
\]
The difference between \(1/2-\tau^2\) and the normalized budget \(\tau-15\tau^2/8\) of (2) is
\(1/2-\tau+7\tau^2/8\ge7/32\) for \(0\le\tau\le1/2\). This is greater than \(2B/M^2\le1/5\), a contradiction.

### A bound per edge

Apply this to the cut of \(C_0\) from its complement, where \(B=0\). The star of \(u\) has more than half its vertices in \(C_0\) by (3). The same holds throughout the component by propagation. For any selected edge in it, take \(x,y\) on the **outside**. We have \(2x+y<1\), by adding the two outside counts. In fact \(k<1/2\). Otherwise when \(x\le s\) use the previous calculation. If \(x>s\), just the terms with factor \(x\) in (18) give more than
\[
   x(2\tau-1+3x)\ \ge\ (1-\tau^2)/4\ \ge\ 3/16,
\]
using \(x>(1-\tau)/2\) and \(y<1-2x\).

Return to integer counts \(i=|W\setminus C_0|,\ j=|P\setminus C_0|\). Thus \(i+j\le d/2\) by integrality. In \(\Lambda-2t\) the two endpoints cost at least \(2i+j\) in deficits. The \(i\) outside common vertices cost at least \(i(M-i-j)\) in slot charges. In addition there are \(i(2t-j)+(M-t-i-2)j\) missing common-private pairs across the cut with the two endpoints omitted. None of these are the forced \(2t\) misses. Consequently
\[
 i(d+3+2t-i)+j(d-t-3i)\le t(d-2t)-2 .                            \tag{19}
\]
An outside conflict must have both ends outside the component. Thus the number at this edge is at most \(\binom i2+ij\).

**Claim.** This number is at most \(a_0=\lfloor d^2/160\rfloor\). Put \(x=i/d,\ y=j/d,\ z=t/d\) for this calculation only. By (19),
\[
       x(1+2z-x)+y(1-z-3x)<z-2z^2 .                             \tag{20}
\]
If \(3x>1-z\), replace \(y\) on the left by \(1/2-x\) for a lower bound. The result is \(2x^2-3x/2+1/2+z(3x-1/2)\ge7/32>1/8\), impossible. So we can drop the \(y\)-term. Maximizing in \(z\) gives \(1-12x+12x^2>0\), hence \(x<1/10\) as \(x\le1/2\).

Suppose \(x^2/2+xy\ge1/160\). Then \(x\ge1/80\) and \(y\ge y_0=1/(160x)-x/2>0\). Maximizing in \(z\) in the full (20) gives
\[
             1-12x+12x^2-6y+20xy+y^2>0 .
\]
The expression decreases for \(0\le y\le1/2\), so it is positive at \(y_0\). Multiply by \((160x)^2\) to obtain
\[
 0<57600x^4-230400x^3+28640x^2-960x+1
 \le x(-224640x^2+27840x-870)<0 .
\]
Here \(1\le90x-800x^2\) on \([1/80,1/10]\) and the final quadratic has negative discriminant. This proves the claim.

### The degree-19 matching

For \(d=19\) the relaxed bound allows two outside conflicts. In fact **all conflicts between distinct components form a matching**. Use any selected component in place of \(C_0\). Inequality (19) still holds, since its derivation allows \(i(M-i-j)\) to be negative. We no longer assume \(i+j\le d/2\).

Count again, replacing the slot charge of the outside common vertices by zero. Each outside private vertex misses both endpoints in \(F\). Only one of those misses is forced by the host, giving \(j\) extra misses. Thus
\[
        2i+j+i(2t-j)+(d-t-i)j\le t(d-2t)-2.
\]
For a conflict we need \(i\ge1,\ i+j\ge2\). With \(1\le t\le9,\ i+t+2\le20,\ 0\le j\le2t\), the two inequalities leave just \((t,i,j)=(4,1,1),(5,1,1)\). In either case \(\binom i2+ij=1\). Both the integer script and Lean check this enumeration. Section 8 handles the resulting omissions even if their colors are chosen independently.

## 7. A matching and a dense set of universal edges

Color \(F\setminus F_0\) with \(K\) colors by minimality, using the ambient conflict graph. At each \(e\in F_0\) let \(L_e\) be the list of colors left after deleting the colors of outside conflicts. Write \(A_e=K-|L_e|\). Section 6 gives \(A_e\le a_0\).

Form the **compatibility graph** on \(F_0\) by joining two distinct edges exactly when they do not conflict. A maximum matching partitions \(F_0\) into \(k\) groups, each a matched pair or a singleton, with \(k\) as small as possible. Within a group one common color suffices. If \(k\le K-2a_0\), assign distinct permissible colors greedily, since each group excludes at most \(2a_0\) colors. We may therefore assume
\[
                   k>K-2a_0,\qquad b=K-k<2a_0\le d^2/80.
\]
At this point \(b\) could be negative.

### A matching obstruction

There is a subset \(F'\subseteq F_0\) of size \(m=K+q\) on which the induced compatibility graph has at least \(2k-m\) odd components. This follows from the Tutte–Berge formula. Directly, by (13) we have \(|F_0|<2(k-1)\). Adjoin \(2(k-1)-|F_0|\) new vertices adjacent to all others and each other. A perfect matching on the resulting \(2(k-1)\) vertices would give at most \(k-1\) groups by retaining the old-old pairs. By Tutte's theorem some deletion set \(D\) leaves more than \(|D|\) odd components, hence at least \(|D|+2\) by parity. It must contain all the new vertices, since one remaining new vertex would make the graph connected. The remaining old vertices give \(F'\) as claimed.

Indeed, \(m=2(k-1)-|D|\), so \(|D|+2=2k-m\). Since \(|F_0|<2(k-1)\), at least one new vertex was added. Hence \(|D|\ge1\) and there are at least three components. Also \(m\ge 2k-m\), so \(m\ge k\) and \(q+b\ge0\). At an edge in a component of order \(z\) the closed conflict count inside \(F'\) is at least \(m-z+1\), since every edge in any other component conflicts with it. By (2) this gives \(m-z+1\le K+Q\). Taking a smallest component first gives \(m\le3(K+Q-1)/2\). Hence
\[
 2k-m\ge K/2-4a_0-3Q/2+7/2>4
\]
for \(d\ge4\). With at least five components we obtain \(m\le5(K+Q-1)/4\).

Let \(\mathcal L\) consist of the singleton components, viewed as original edges. These are precisely the universal vertices of the conflict graph on \(F'\). Each nonsingleton odd component uses at least two vertices beyond its first. If there are \(o\) odd components and \(\ell=|\mathcal L|\), then
\[
 \ell\ge o-(m-o)/2\ge3k-2m>0 .
\]
For the strict inequality use \(k>K-2a_0,\ m\le5(K+Q-1)/4\), and \(K/2-6a_0-5Q/2>0\). At any universal edge the closed count is \(m\), so \(q\le Q\). Thus
\[
             2(K-\ell)\le4q+6b\le 13d^2/40.                     \tag{21}
\]
Let \(T'\) be the set of endpoints of \(\mathcal L\). We show that the number of **host** edges leaving \(T'\) satisfies
\[
                         e_G(T',\overline{T'})\le 8b.             \tag{22}
\]
In particular this will show that \(b\ge0\).

### Case 1. Positive excess \(q>0\)

Write \(M+r\) for the number of vertices incident to \(F'\), its support. We have \(r>0\) since \(m>K\). At every universal edge, (1) applied to \(F'\) shows that the support lies in its \(U\), hence \(r\le t<d/2\) and \(|W|\le M-r\).

Call a support vertex low if its deficit \(\delta'_x=d-d_{F'}(x)\) is less than \(r\). The total deficit on the support is \(rd-2q\), so there is a low vertex. Every low \(x\) has \(T'\subseteq S_x\). Indeed if \(a\in T'\setminus S_x\), choose a universal edge \(ab\). Every selected neighbor of \(x\) in \(F'\) lies in \(W\setminus\{a\}\), as \(x\notin W\). Hence \(d_{F'}(x)\le d-r\), a contradiction.

Write \(|T'|=M-p\), \(p\ge0\), and let \(Y'\) consist of the other \(r+p\) support vertices. We claim \(q\le rp\). If \(T'\) has no low vertex, use \(rd-2q\ge r(M-p)\). Otherwise choose a low \(x\in T'\). At least \(r\) members of \(Y'\) lie outside \(S_x\). They are independent in \(F'\) by (1) at a universal edge at \(x\). Hence \(e_{F'}(Y')\le rp+\binom p2\). Each \(w\in T'\) has at most \(p+\delta'_w\) selected neighbors in \(Y'\), since low vertices have at most \(p\) slots there and for the others \(p+\delta'_w\ge|Y'|\). It follows that
\[
 \begin{aligned}
 2m&=\sum_{w\in T'}d_{F'}(w)+e_{F'}(T',Y')+2e_{F'}(Y')\\
   &\le(M-p)(d+p)+2rp+p(p-1)=2K+2rp .
 \end{aligned}
\]

Thus \(p>0\). Since \(\ell\le\binom{M-p}2\), (21) gives
\[
              p(2d+1-p)\le4q+6b\le 13d^2/40 .
\]
The left side is increasing up to \(p=d\), and its value at \(d/5\) exceeds \(13d^2/40\). Thus \(p<d/5\).

We claim \(r\le d/4\). Otherwise the number \(v\) of low vertices in \(T'\) satisfies
\[
 v\ge M-p-\frac{(M-p)d-2\ell}{r}
   \ge M-5p+\frac{pd-6b}{r}
   \ge M-5p+\frac{pd-3d^2/40}{r}.
\]
If \(p<3d/40\), use \(r>d/4\) to get \(v>M-p-3d/10\). Otherwise \(r<d/2\) gives \(v\ge 1+17d/20-3p\). In particular \(v>1+d/4\), and \(v\ge1+7d/20\) for \(p\le d/6\).

No two low vertices in \(T'\) can form a universal edge. Both stars contain \(T'\), so their union has size at most \(M+p<M+r\). Therefore
\[
 v(v-1)\le 2\left(\binom{M-p}2-\ell\right)
    \le \min(4rp+6b,13d^2/40)-p(2d+1-p).
\]
For \(p\le d/6\) this is at most \(3d^2/40+p^2<(7d/20)^2\). For \(p>d/6\) it is less than \((13/40-11/36)d^2<(d/4)^2\). Both are impossible. Thus \(r\le d/4\), and
\[
 e_G(T',\overline{T'})\le (M-p)d-2\ell
                    \le4rp+6b-pd\le6b .
\]
This gives \(b\ge0\) and (22).

### Case 2. Nonpositive excess \(q\le0\)

Here \(b\ge0\). If \(|T'|\le M\), (21) bounds the cut by \(Md-2\ell\le6b\). Suppose \(|T'|=M+r\) with \(r>0\), now measuring only the support of \(\mathcal L\).

Every \(x\in T'\) misses some \(y\in T'\setminus S_x\). For any \(yz\in\mathcal L\), all edges in \(\mathcal L\) conflict pairwise, so
\[
 T'\subseteq S_y\cup S_z,\qquad
 N_{\mathcal L}(x)\cup\{y\}\subseteq S_y\cap S_z .
\]
Indeed, since \(x\notin S_y\), every edge of \(\mathcal L\) at \(x\) must have its other end in the intersection. Thus \(d_{\mathcal L}(x)\le d-r\). Write \(s_x=d-r-d_{\mathcal L}(x)\ge0\). Their sum is
\[
              D_* = 2(K-\ell)-r(r+1)\le6b-r(r+1).
\]
In particular \(r<d/3\).

Fix \(x\) minimizing \(s_x=s_*\), put \(X=N_{\mathcal L}(x)\), \(Y=T'\setminus S_x\), and note \(|Y|\ge r\). For every \(y\in Y\) and \(yz\in\mathcal L\), the union in the last display contains at most \(s_*\) vertices outside \(T'\), by the intersection bound. So \(y\) and \(z\) each have at most \(s_*\) host neighbors outside \(T'\). For \(w\in X\) having no \(\mathcal L\)-neighbor in \(Y\), all of \(Y\) still belongs to \(S_w\) by the same intersection bound, using an edge at each \(y\in Y\). Thus at least \(r\) host slots at \(w\) are occupied in \(T'\) in addition to its \(\mathcal L\)-neighbors.

We have proved that every \(w\in X\cup Y\) sends at most \(s_w\) links outside \(T'\). The at most \(1+r+s_*\) remaining vertices each send at most \(r+s_w\). Hence
\[
 e_G(T',\overline{T'})\le D_*+r(1+r+s_*)\le6b+rs_*\le8b ,
\]
using \(s_*\le 6b/(M+r)\) and \(r<d/3\). This finishes (22).

### Bounding all omissions together

In both cases \(|T'|\le M+d/3\). By (21) the average \(\mathcal L\)-degree on \(T'\) exceeds \(M/2-1\), since
\(dM-13d^2/40>(M+d/3)(M/2-1)\). Thus some vertex in \(C_0\) has more than half of its closed star in \(T'\). Apply the propagation rule of Section 6 to \(T'\), using (22) and \(b\le d^2/80\). Every member of \(C_0\) has more than half its star in \(T'\). Each vertex of \(C_0\setminus T'\) therefore sends at most as many host links outside \(C_0\) as into \(T'\). Since \(T'\subseteq C_0\), it follows that
\[
                    B_G:=e_G(C_0,\overline{C_0})\le8b .
\]

Every conflict between \(F_0\) and \(F\setminus F_0\) uses at least three host links across this cut and hence contains a pair of disjoint cut edges. Such a pair identifies the two conflicting edges uniquely by grouping endpoints on the same side. Choosing one pair for each conflict is therefore injective. Each forbidden color needs at least one conflict, so
\[
               \sum_{e\in F_0} A_e\le\binom{B_G}{2}
                       \le32b^2\le(4/5)bK.                      \tag{23}
\]

## 8. Finishing the extension

Give each of the \(k\) groups cost \(\sum_{e\text{ in group}} A_e\). This bounds the number of colors forbidden at one or both of its edges. Order the groups by decreasing cost. At index \(i\), starting at 1, if \(i\le K-2a_0\), at least \(i\) colors are permissible since every group costs at most \(2a_0\). Otherwise \(i>K-2a_0\ge39K/40\). By (23) its cost is at most
\[
                             \frac{4bK}{5i}\le b .
\]
So there are at least \(K-b=k\ge i\) permissible colors in this case as well. Assign a color unused by the earlier groups. This extends the coloring without changing any outside color, contradicting \(\chi(H[F])>K\) and proving the theorem.

### Arbitrary omissions of one color

The argument gives an additional list statement. Let \(F\) be **any** nonempty selection with all \(h_e\ge K+1\) in a regular host, and take \(F_0\) as in Section 4. For \(d\ge13\), \(H[F_0]\) is \((K-1)\)-choosable.

Indeed, (13) holds and \(a_0\ge1\). If the minimum number of groups satisfies \(k\ge K\), Section 7 through (22) gives \(b=0\), since no outside coloring was used there. In Case 1 we would have \(p>0\) and \(p(2d+1-p)\le4rp\le dp\), impossible. In Case 2 we must have \(q=0,\ \ell=K,\ |T'|=M\) by \(q+b\ge0\), (21), the bound on \(D_*\) and the number of possible edges. Then \(T'\) induces a complete graph saturating all its host degrees. Its edges have \(t=0\), contrary to (2) for the original selection. Thus \(k\le K-1\).

With a palette of \(K\) and at most one color omitted per edge, color the pairs first, then the singletons. There are fewer than \(K-2\) pairs by (13), each with at least \(K-2\) common colors. Each singleton has at least \(K-1\ge k\) choices. This proves the assertion for lists from this palette and covers the degree-19 matching of outside conflicts left by the Round 1 analysis.

For arbitrary lists of size \(K-1\), use the following elementary argument. A partition into \(k\) independent groups of size at most two guarantees \(k\)-choosability. If two members of a pair have a common color, assign it to both and delete it from all remaining lists, then apply induction on \(k\). Otherwise the lists in every pair are disjoint. A nonempty subfamily meeting each group in at most one member has union size at least \(k\), and a subfamily containing a pair has union size at least \(2k\). Hall's theorem gives distinct colors. This corollary is independent of the proof of the conjecture.

## 9. Allowing different lists at every edge

**List theorem.** Give each edge \(e\) any finite list \(L_e\) of at least \(K=\binom{d+1}{2}\) colors. There is a D-coloring with the color of \(e\) in \(L_e\) for every edge. The palette may have any size. Since the graph and lists are finite, we can label the union of all lists by \(\mathrm{Fin}\,p\) for some natural number \(p\).

The [formal proof](list_coloring.lean) uses the same component estimates and matching obstruction. A paired group may now have disjoint lists. The next lemma resolves this by allowing the two members to use different colors.

### A list criterion for pairs and singletons

Let a graph on \(n\) vertices be partitioned into \(k\) independent groups of size one or two. Write \(L_x\) for the list at \(x\), and call \(x\) short if \(|L_x|<k\). Let \(r\) be the number of short vertices. Sufficient conditions for a list coloring are

1. every vertex has at least \(r\) colors, and
2. in every pair \(x,y\) containing a short vertex, \(|L_x|+|L_y|\ge n\).

**Proof.** Restricting to a subset of the vertices preserves both conditions, since the number of nonempty groups cannot increase and any remaining short vertex was short before. Suppose a counterexample has the fewest vertices.

We first show that the union of all lists has size less than \(n\). Let \(P(X)=\bigcup_{x\in X}L_x\). If Hall's inequalities hold, distinct representatives give the required coloring. Otherwise take \(X\) maximizing the positive deficiency \(|X|-|P(X)|\). For any \(U\) disjoint from \(X\), maximality applied to \(X\cup U\) gives
\[
                         |P(U)\setminus P(X)|\ge |U|.
\]
By Hall's theorem the vertices outside \(X\) have distinct representatives avoiding \(P(X)\). If \(X\) were proper, minimality would give a coloring of \(X\) and hence of the entire graph. Thus \(X\) is the whole vertex set, proving the claim.

Every pair now has a common color. The sum of its list sizes is at least \(n\) by condition 2, or at least \(2k\ge n\) if neither vertex is short. Also each singleton has a nonempty list, by condition 1 if it is short.

Choose a pair meeting a short vertex if possible. Failing that, choose a short singleton, and if there are no short vertices choose any group. Assign one common color to the chosen group and remove it from all other lists. This removes one group, so no new short vertex can arise. If \(r>0\), at least one short vertex disappears. Consequently every remaining list still satisfies condition 1. If any remaining pair contains a short vertex, we removed a pair. The order dropped by two and the sum of the two list sizes fell by at most two, preserving condition 2. Minimality now gives the desired coloring, a contradiction. \(\square\)

### Applying the criterion

Take a minimal counterexample for the assigned lists, selecting edges \(F\) as in Section 1 and keeping their assigned lists. An edge with closed count at most \(K\) can be colored last. Thus the same hypotheses \(h_e\ge K+1\) hold. Color the complement of \(F_0\) in \(F\) by minimality, then remove all outside conflict colors from each list on \(F_0\). Denote the resulting lists by \(L'_e\) and the number of outside conflicts of \(e\) by \(c_e\). Use the \(k\) groups of Section 7. We have
\[
   |L'_e|\ge K-c_e\ge K-a_0,\qquad
   n=|F_0|<2(K-2a_0).
\]
This gives condition 2 for every pair.

If any vertex is short, then \(k>K-a_0\), so the matching argument of Section 7 gives \(b=K-k\ge0\). The proof of (23) counted the conflicts themselves, giving
\[
       r(b+1)\le \sum_{e\in F_0}c_e\le(4/5)bK,
\]
since a short vertex has \(c_e\ge K-k+1\). Therefore \(r\le4K/5\le K-a_0\). This is condition 1, and it also holds when \(r=0\). The criterion now extends any given outside coloring without changing it. This contradicts minimality and proves the list theorem.

### Sharpness for every degree

In \(K_n\), two incident edges have different colors by properness. For disjoint edges \(ab,xy\), take \(a,x\) as the joined pair of a diamond with other vertices \(b,y\). The two edges must again have different colors. Thus every coloring is injective on the edges. Assigning distinct colors shows
\[
                      \chi'_D(K_n)=\binom n2 .
\]
This includes the empty graph and the single vertex. Taking \(n=d+1\) shows sharpness in each degree. For \(d\ge1\), identical lists of size \(K-1\) on the clique also show that the list theorem is sharp. The formal proof of equality is `d_chromatic_index_complete` in [list_coloring.lean](list_coloring.lean).

## 10. Reproduction and scope of verification

From this directory run

```sh
python3 -B verify_uniform.py
```

This command requires Python 3.10 or newer with the standard library. It checks both quadratic certificates, the covering for (16), the stated degree-19 enumeration and auxiliary numerical inequalities. For a homogeneous quadratic \(P\), the coefficient of \(x_i^2\) is \(P(e_i)\) and that of \(x_i x_j\) for \(i<j\) is \(P(e_i+e_j)-P(e_i)-P(e_j)\). This is coefficient extraction on all monomials. The masks, prices and all positive-part operations in the quadratic checker are independent of the input vector. Numerical optimization helped find the tables. Only integer and rational operations on the supplied witnesses enter their verification.

The theorem concerns the original finite simple graph statement. All estimates also handle extra edges on the four vertices of a diamond. No coloring search, restriction on graph order, or bounded-degree table from an earlier round is needed in this proof.

### Lean verification

With a built [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/81b9ece3370fcb843744d41c74fa69ae8a125ac4) using Lean 4.36.0, set `attempt` to the absolute path of this directory, then run the following from that checkout.

```sh
lake env bash "$attempt/check_lean.sh"
```

[solution.lean](solution.lean) is a single file with the original `public import FormalConjecturesUtil`. It proves `Arxiv.«2606.06831».d_chromatic_index_le`. The only change to the problem metadata in that file is the category from `research open` to `research solved`. The original file is untouched. For a direct check, `lake env lean -j2 -DwarningAsError=true "$attempt/solution.lean"` suffices.

The script builds both proof files in a new temporary directory, checks the original SHA-256 and declaration text, and extracts the original definitions and theorem type into a fresh namespace. Lean checks definitional equality of both definitions by `rfl`, then proves the extracted statement by applying the result. The main theorem, this application, the list theorem and the complete graph equality depend only on `propext`, `Classical.choice` and `Quot.sound`. There are no unfinished proofs, custom axioms or calls to native decision procedures. The two coefficient tables use integer scale \(10^{10}\). The rectangles use rational arithmetic. All finite decisions are checked by kernel reduction. The script also generates Lean tests from the Python computation. They check every entry of both symmetrized matrices, including twice each diagonal coefficient, and compare both subdivision trees and all 120 pairs of leaf values by definitional equality.

For a replay including the transitive dependencies of all results, run

```sh
lake env bash "$attempt/check_lean.sh" --replay
```

This exports the original theorem, `Arxiv.«2606.06831».d_list_coloring`, the complete graph equality, the two one-omission results, both extension theorems, and the degree-19 enumeration and matching theorem with `leanexport`. The script verifies that all nine proofs are present and replays the export from an empty environment with `leanchecker` and `leanchecker-paranoid`. It also runs the independent Rust type checker `nanoda_bin` with a strict allowlist of the three axioms above. All three programs are in the tested Linux Lean 4.36.0 distribution. The script removes the temporary build and export on exit.

### Guide to the formal proof

Names in the table are relative to `Diamond`. Finite cardinalities used in inequalities are cast to real numbers by `sz`. The formal proof implements minimality by strong induction on the selected set. In Section 8 it uses the equivalent greedy test that every nonempty subfamily of groups contains a group with at least as many permissible colors as there are groups in that subfamily.

| Argument | Main declarations |
| --- | --- |
| Conflict count and budget (1)–(3) | `Host.Core`, `Host.Valid.global_bound`, `Host.Root.mu` |
| Shared neighbors and path (4)–(8) | `Host.Core.two`, `Path.three_steps`, `Host.Core.three` |
| All distance layers (9)–(12) | `Cut.no_cross`, `Host.Root.weight`, `Host.Root.volume_start` |
| Component size (13)–(17) | `Vol.certificate`, `Host.Root.cut_avg`, `Host.Root.matching_room` |
| Exterior count (18)–(20) | `Host.Root.exterior`, `degree19`, `Host.Core.matching19` |
| Matching, dense set and cut (21)–(23) | `Pairing.tutte_barrier`, `Host.Root.barrier`, `Host.Dense.cut`, `Host.Dense.total` |
| Lists from a fixed palette and extension | `Host.Root.one_omission`, `Host.Root.lists`, `Host.Root.extend` |
| All finite simple graphs | `Host.color`, `Host.regular`, `complete`, then the original theorem |
| Arbitrary lists (§9) | `small_union`, `Groups.choose_lists`, `Host.Root.choose_lists`, `Host.Root.choose_one_less`, `Host.Root.extend_lists`, `Host.choose_all` |

### Earlier computations

The earlier [Round 1 report](solution_round1.md) and [draft from the handoff branch](solution_round2.md) document the bounds and computations before the uniform proof. Round 1 used its shared-neighbor test (10) to bound overlap in layer 3 and then excluded layer 4. Here (7) gives the overlap directly. The weights in (10)–(12) charge every later layer to the same boundary counts used in (14)–(16). This allows the component to have arbitrary depth.

I reproduced the 8,780 instances of [explore.py](explore.py) and 60 instances of [switched.py](switched.py). Every instance had a verified coloring. The [earlier finite check](round2_finite.cpp) through degree 65 reproduced the recorded 378 rows, including 4,987,015 triples, 38,733,792 four-root cases and 109,474,061 layer cases. These runs helped identify which constraints to combine. The uniform proof has no dependency on those searches or bounded-degree enumerations.
