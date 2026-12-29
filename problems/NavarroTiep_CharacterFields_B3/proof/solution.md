# Navarro–Tiep B3 on character fields

**Problem**  `Paper_NavarroTiepCharacterFieldsConjecture`  
**Paper proof.** The argument uses the classification of finite simple groups and the character theory of finite reductive groups. Three Lean files verify reductions and auxiliary lemmas. Section 8 describes their scope and the reproducibility checks.

## 1. Strategy and exact target

**Theorem (Navarro–Tiep B3).** Let $G$ be a finite perfect group with $G/Z(G)$ simple. Let $p$ be an odd prime and $\chi$ an irreducible complex character of $G$ of degree prime to $p$. Put $c(\chi)=p^a m$ with $p\nmid m$, where $c(\chi)$ is the least positive cyclotomic modulus of the field of all its values. There is an element $g$ of $p$-power order, possibly $1$, such that $\mathbb Q(\chi(g))$ is contained in $Q_{p^a}$ with index prime to $p$.

For a prime $r$, write $m_r$ for the $r$-part of a positive integer $m$ and $m_{r'}=m/m_r$. Let $Q_n=\mathbb Q(\exp(2\pi i/n))$. Write $a(\chi)=v_p(c(\chi))$, and put $a=a(\chi)$. Here $p$ is odd. We seek a single element $g$ of $p$-power order such that
\[
        \mathbb Q(\chi(g))\subseteq Q_{p^a},
        \qquad p\nmid [Q_{p^a}:\mathbb Q(\chi(g))].
\]
The proposed proof uses a linear character of a Levi subgroup to detect a high conductor. Tensoring Lusztig induction with Steinberg lets us count linear constituents after ordinary induction. Two points are important. We centralize the **$p$-part** of the semisimple parameter, and we count **all** copies of linear constituents of the specified order. In particular, the argument does not require a regular element with a prescribed fusion pattern.

The comparison copy `original.lean` agrees with the repository file after newline normalization. `FormalConjecturesUtil` imports Mathlib. In `Mathlib/RepresentationTheory/Character.lean`, `FDRep.character` is the trace of the representing linear map. `CategoryTheory.Simple` is the nonzero simple object condition, giving irreducibility here. A perfect group has perfect quotients, so the nontrivial simple quotient in `IsQuasisimple` is nonabelian. The conductor is the least **positive** integer in the definition. The set is nonempty since every matrix for $g$ has eigenvalues of order dividing $|g|$. The identity is allowed by `IsPElement`.

For a $p$-element of order $p^k$, its value belongs to $Q_{p^k}\cap Q_{c(\chi)}=Q_{p^{\min(k,a)}}\subseteq Q_{p^a}$. Indeed $Q_uQ_v=Q_{\operatorname{lcm}(u,v)}$, and degrees give $Q_u\cap Q_v=Q_{\gcd(u,v)}$. The degree in the problem is therefore the exact quotient of the two absolute degrees as in Lean. If $a\le1$, use $1$ since the numerator is $1$ or $p-1$.

For $a\ge2$, the cyclic group $\operatorname{Gal}(Q_{p^a}/\mathbb Q)$ has a unique subgroup of order $p$, with fixed field $Q_{p^{a-1}}$. The desired condition is precisely
\[
                     \chi(g)\notin Q_{p^{a-1}}.                 \tag{1}
\]
Fix a Sylow $p$-subgroup $P$. Every $p$-element is conjugate into $P$, so it suffices to prove (1) there. For $j\ge1$ let $\sigma_j$ fix all roots of order prime to $p$ and act by $1+p^j$ on all $p$-power roots. Its restriction to any finite cyclotomic field has $p$-power order. On $Q_{p^b m}$ with $p\nmid m$ it has fixed field $Q_{p^{\min(b,j)}m}$, by the order of $1+p^j$ modulo $p^b$. Hence
\[
             \chi^{\sigma_j}=\chi\quad\Longleftrightarrow\quad a(\chi)\le j.
                                                               \tag{2}
\]
The conductor divides every modulus of a cyclotomic field containing the values, by the intersection formula and minimality. This also justifies using (2) on any larger common cyclotomic field.

## 2. A finite counting argument

For a character $\beta$ of a $p$-group $P$ and $d\ge2$, put
\[
  N_d(\beta)=
    \sum_{\substack{\mu\in\operatorname{Irr}(P),\ \mu(1)=1\\ o(\mu)=p^d}}
           [\beta,\mu]_P .
\]
Here $o(\mu)$ is its order in the group of linear characters. This is the contribution modulo $p$ of the linear characters in the corresponding conductor layer of Isaacs–Navarro. Compare [Hung, Lemmas 2.1–2.2 and Section 3](https://arxiv.org/pdf/2608.17871). We give the counting proofs to specify their scope.

**Detection.** If $\beta^{\sigma_{d-1}}=\beta$, then $p\mid N_d(\beta)$. Indeed $\sigma_{d-1}$ preserves the multiplicities and has no fixed linear character of order $p^d$. Its orbits there all have size $p$. Thus a nonzero count modulo $p$ detects a value moved by $\sigma_{d-1}$.

**Linear twist.** If $\beta^{\sigma_1}=\beta$ and $\lambda$ is linear of order $p^d$ on $P$, then
\[
                       N_d(\lambda\beta)\equiv\beta(1)\pmod p. \tag{3}
\]
To see this, let $\mu$ run through the linear constituents of $\beta$, with multiplicities. The condition $o(\lambda\mu)=p^d$ is stable under $\mu\mapsto\mu^{1+p}$. In fact it first requires $\mu^{p^d}=1$. Under this restriction the extra factor $\mu^p$ disappears on raising to $p^{d-1}$. Every fixed $\mu$ has $\mu^p=1$ and hence qualifies, since $d\ge2$. All other orbits have size divisible by $p$. The count of qualifying copies is therefore congruent to the total number of linear copies. The remaining irreducible constituents have degree divisible by $p$, proving (3).

**Ordinary induction.** Suppose $P\le L\le H$ and $P\in\operatorname{Syl}_p(H)$. For a character $\gamma$ of $L$,
\[
 N_d\big((\operatorname{Ind}_L^H\gamma)|_P\big)
             \equiv [H:L]N_d(\gamma|_P)\pmod p .              \tag{4}
\]
Apply Mackey to the action of $P$ on $H/L$. A nonfixed orbit gives a term induced from $K<P$. Choose a maximal subgroup containing $K$, and a nontrivial linear character $\eta$ of its order-$p$ quotient in $P$. By Frobenius reciprocity the multiplicity of $\mu$ in this term depends only on $\mu|_K$. Translation by $\eta$ preserves both this multiplicity and the set of characters of order $p^d$. Its orbits have size $p$. For a fixed coset $xL$, $x^{-1}Px$ is a Sylow subgroup of $L$, so after adjusting $x$ on the right by an element of $L$ it normalizes $P$. Its term has the same count as $\gamma|_P$. The number of fixed cosets is $[H:L]$ modulo $p$. This proves (4).

We will apply (3) and (4) to show that a rational-valued character times $\chi$ is moved on $P$. This implies that $\chi$ is moved there as well.

## 3. Reducing to finite reductive groups

**Classification and finite exceptions.** Use the Schur covering theorem and the classification, including the Schur multipliers. Each quasisimple group over a nonabelian simple group is a quotient of its universal central extension by a subgroup of the center. Inflation preserves the degree, irreducibility and every character value, hence the conductor. A witnessing $p$-element maps to a $p$-element with the same value even when the kernel has $p$-torsion. This works also for a noncyclic universal center. We give details supplementing [Navarro–Tiep, Theorem 6.1, pp. 20–21](https://doi.org/10.1017/fmp.2021.1).

* For $A_n$ and $2.A_n$ with $n\ge8$, consider the power map realizing $\sigma_1$ on roots of order dividing the exponent of the cover. Its permutation on classes has $p$-power order. A unit power preserves cycle type in $S_n$. Each $S_n$-class in $A_n$ splits into at most two $A_n$-classes, so the power map fixes each. Over any one fixed $A_n$-class there are at most two classes in $2.A_n$, since lifts of a fixed representative differ by a central involution. The power map fixes these as well. Thus it fixes every character value, giving $a\le1$. The remaining alternating groups have universal covers $2.A_5,6.A_6,6.A_7$.
* Check all sporadic groups and their central covers, these small alternating covers, the Tits group and the exceptional multipliers in [Hiss–Husen–Magaard, Chapter 5, Tables 1–2](https://www.math.rwth-aachen.de/homes/Gerhard.Hiss/Preprints/ImIrrMod.pdf). The [cover inventory](cover_inventory.json) lists the universal tables and their central kernels as sets of class positions. We use the Schur multiplier recorded by the [GAP Character Table Library, `ExtensionInfoCharacterTable`](https://docs.gap-system.org/pkg/ctbllib/doc/chap3.html) for each simple quotient. We compare the distribution of element orders in this multiplier with that in the proposed cover's center and check the order of the quotient. The multiplier label `(3x4^2)` and the table prefix `(4^2x3)` describe the same group. The sporadic universal covers with nontrivial center are $2.M_{12},12.M_{22},2.J_2,3.J_3,2.HS,3.McL,6.Suz,2.Co_1,2.Ru,3.O'N,6.Fi_{22},3.Fi_{24}',2.B$. The other thirteen are $M_{11},M_{23},M_{24},J_1,J_4,Co_2,Co_3,He,HN,Ly,Th,Fi_{23},M$.
* In ATLAS notation the remaining simple quotients checked, in addition to $A_5,A_6,A_7$, are $A_8,L_3(2),L_3(4),U_4(2),U_4(3),U_6(2),S_6(2),O_7(3),O_8^+(2),Sz(8),G_2(3),G_2(4),F_4(2),{}^2E_6(2),{}^2F_4(2)',L_2(8),U_3(3)$. Here $S_6(2)$ denotes the symplectic group. In particular $Sp_4(2)'\cong A_6$, $\;{}^2G_2(3)'\cong L_2(8)$ and $G_2(2)'\cong U_3(3)$. Use the full multipliers, including $C_4\times C_{12}$ for $L_3(4)$, $C_3\times C_{12}$ for $U_4(3)$, $C_2\times C_6$ for $U_6(2)$ and $\;{}^2E_6(2)$, and $C_2^2$ for $O_8^+(2)$ and $Sz(8)$.
* For each universal table let $e$ be the lcm of its class orders. For each odd prime $p$ with $p^2\mid e$ choose $k\equiv 1+p\bmod e_p$ and $k\equiv1\bmod e_{p'}$. For every row of degree prime to $p$ test invariance on all columns under $x\mapsto x^k$. By (2) this suffices for the low levels. Of the 46 tables above, 45 have no high eligible row. On the remaining $L_2(8)$ table three eligible rows have $p=3,a=2$, each detected on a class of order $9$. This also follows from the values $-(\zeta_9^j+\zeta_9^{-j})$ on a generator of a nonsplit torus for $j=1,2,4$. The [independent calculation](independent.g) tests successive higher layers by power maps and checks the sum of the squared degrees of the rows killing each central kernel against the order of that quotient. The [cross-check](crosscheck.py) verifies that the expected number of central subgroups occurs and that every high row and its full set of witness columns agree with the export. Section 7 gives a second test. Thus the role of the finite calculation in part (iii) of the cited proof is explicit here.
* For the remaining simple groups of Lie type, the simply connected fixed point group in the defining characteristic $r$ gives the universal cover. If $p=r$ is odd, [Navarro–Tiep, proof of Theorem 6.1(i)](https://doi.org/10.1017/fmp.2021.1) gives a field contained in $Q_{|G|_{p'}}(\zeta_p)$ on this cover, including the separate $E_8$ case at $5$. Thus $a\le1$. This invokes their defining-characteristic result only on the generic cover.

It remains to work with a simply connected cover $G=\mathbf G^F$ in characteristic $r\ne p$. Include ordinary Frobenius maps and the exceptional Steinberg maps of Suzuki and Ree type.

Use $H=G$ except for the following two situations, with $\epsilon=1$ for the split and $-1$ for the unitary or graph-twisted form.

* In type $A_{n-1}$, when $p\nmid q-\epsilon$, use $H=\operatorname{GL}_n(q)$ or $\operatorname{GU}_n(q)$, respectively. Here $\operatorname{GU}$ denotes the full unitary isometry group.
* In type $E_6^\epsilon$, when $p=3$ and $3\nmid q-\epsilon$, take the regular embedding obtained from $(\mathbf G\times\mathbb G_m)/\{(z,z^{-1}):z\in Z(\mathbf G)\}$, identifying the center with $\mu_3$. On the added torus take Frobenius $u\mapsto u^{\epsilon q}$, agreeing on $\mu_3$ with the action on $Z(\mathbf G)$. Take $H$ to be the fixed points of the quotient algebraic group. The quotient torus is isomorphic to $\mathbb G_m/\mu_3$ with this Frobenius.

In both cases $H/G$ is cyclic of order $q-\epsilon$, prime to $p$, by Lang's theorem. The algebraic group $\mathbf H$ has connected center and simply connected derived group. Its dual has simply connected derived group and connected center too. The map $\mathbf H^*\to\mathbf G^*$ is onto with central torus kernel whose fixed points have order $q-\epsilon$.

Here is the descent justification. Take $\chi_0\in\operatorname{Irr}_{p'}(G)$ of level $a_0\ge2$ and $\chi\in\operatorname{Irr}(H)$ over it. Clifford theory for a cyclic quotient gives a multiplicity-free restriction to a single orbit of size prime to $p$, and $p\nmid\chi(1)$. If $\sigma_{a_0-1}$ fixed $\chi$, it would permute this orbit and have a fixed point. It commutes with conjugation so would fix every point, contrary to (2). Thus $a(\chi)\ge a_0$. Every $p$-element of $H$ lies in $G$. A value of $\chi$ outside $Q_{p^{a(\chi)-1}}$ on such an element is a sum of conjugate-character values. At least one summand is outside $Q_{p^{a_0-1}}$. Conjugating the element gives (1) for $\chi_0$.

From now on $H=\mathbf H^F$ denotes the group just selected. Let $\chi\in\operatorname{Irr}_{p'}(H)$, $a=a(\chi)\ge2$, and choose its rational Lusztig series $\mathcal E(H,s)$, for $s\in H^*=(\mathbf H^*)^{F^*}$. Write
\[
            s=yt=ty,\quad y=s_p,\quad t=s_{p'},\quad o(y)=p^d .
\]
We need $[H^*:C_{H^*}(s)]_{r'}\mid\chi(1)$ with the **full finite centralizer**. Here [GM](https://doi.org/10.1017/9781108779081) denotes Geck and Malle, *The Character Theory of Finite Groups of Lie Type*. If $Z(\mathbf H)$ is connected, this is GM, Theorem 2.6.4 and Corollary 2.6.6. This includes the very twisted cases.

Otherwise embed regularly into $\widetilde{\mathbf H}$ with connected center. In the dual epimorphism let $\mathbf K$ be the central torus kernel. Choose a rational lift $\tilde s$ and $\tilde\chi\in\mathcal E(\widetilde H,\tilde s)$ above $\chi$ as in GM, Lemma 1.7.12 and Propositions 2.5.22, 2.6.16. Use $F^*$ also for the lifted map. Set $\mathbf C=C_{\mathbf H^*}(s)$, $A=\mathbf C/\mathbf C^\circ$ and $\widetilde{\mathbf C}=C_{\widetilde{\mathbf H}^*}(\tilde s)$. The latter group is connected and maps onto $\mathbf C^\circ$ with kernel $\mathbf K$ (GM, proof of Lemma 2.6.20). Indeed the preimage of $\mathbf C^\circ$ is connected, and its commutators with $\tilde s$ take values in the finite $o(\tilde s)$-torsion of $\mathbf K$. Lang's theorem on $\mathbf K$ and $\mathbf C^\circ$ gives
\[
 [\widetilde H^*:\widetilde{\mathbf C}^{F^*}]
   =[H^*:(\mathbf C^\circ)^{F^*}]
   =[H^*:\mathbf C^{F^*}]\,|A^{F^*}|.
\]
The restriction of $\tilde\chi$ is multiplicity free, with $m$ constituents of equal degree, where $m$ is the size of its stabilizer under the linear twists from $\widetilde H/H$ (GM, Theorem 1.7.15 and §2.6.14). Any such stabilizing twist preserves the rational series upstairs. Indeed the restriction norm squared is $m$ and, by induction back from $H$, it is also the sum over quotient twists of their scalar products with $\tilde\chi$. The group of twists preserving that series is isomorphic to $A^{F^*}$ by GM, Remark 2.6.15 and Lemma 2.6.20. In particular $m\mid |A^{F^*}|$, and $|A^{F^*}|$ is prime to $r$ since the twists come from a torus. Applying **only upstairs** the connected-center formula with unipotent label $\rho$ gives
\[
 \chi(1)=[H^*:\mathbf C^{F^*}]_{r'}\,\frac{|A^{F^*}|}{m}\,\rho(1).
\]
This proves the divisibility. Since the centralizer of $s$ centralizes $y$ as well, $p\ne r$ and $p\nmid\chi(1)$ imply
\[
                p\nmid [H^*:C_{H^*}(y)].                     \tag{5}
\]


## 4. An upper bound from the semisimple parameter

I claim that
\[
                         a\le\max(1,d).                       \tag{6}
\]
Set $j=\max(1,d)$ and $\sigma=\sigma_j$. In this section $p\mid |H|$, since $a\ge2$ and $c(\chi)$ divides the exponent of $H$. On a common finite cyclotomic field containing all the roots of unity in the relevant parameter and character calculations, write $\sigma$ as the $k$-th power map on roots of unity. In particular $s^k=s$.

We use the almost $p$-rationality of unipotent characters for odd $p$ recorded by [Hung–Malle–Maróti, p. 12](https://agag-malle.math.rptu.de/~malle/download/almostprat.pdf). We detail the bound, since an exact field identification from a normalized Frobenius eigenvalue would be stronger than needed. Pass to the adjoint quotient, whose unipotent characters pull back bijectively. Each orbit of simple factors gives the fixed points of one factor under an iterate of the Steinberg map. Products of fixed characters remain fixed.

More explicitly, use GM, Proposition 2.3.15 and Remark 4.2.1 for the reduction. Only the upper bound on the odd part of the conductor is needed. In ordinary types the classical unipotent characters are rational (GM, Corollary 4.4.24). In the exceptional tables the root-of-unity factors have odd part of order dividing $15$ and the extra square-root factors are quadratic. This includes the cuspidal pairs and the exceptional principal-series fields for $E_7,E_8$. For the effect of Galois on the eigenvalue with its possible square-root factor see [Srinivasan–Vinroot, Lemma 3.3](https://arxiv.org/pdf/1808.07116). For the very twisted cases see also [Johansson, §3](https://arxiv.org/pdf/2110.10946). The odd part of a quadratic discriminant is square-free. Thus the wild action fixes the relevant roots (including $\zeta_3,\zeta_5,\zeta_{12}$) and square roots, even at $3,5$. No equality with a field generated by a normalized eigenvalue is required.

Here is why the data suffice. For ordinary Frobenius the uniform projection is unchanged, since the torus characters $R_T(1)$ are rational. In exceptional type, GM, Theorem 4.5.3 and Corollary 4.5.4, distinguish the remaining labels by their eigenvalues, with a further principal-series qualification for exceptional families. In the notation of Srinivasan–Vinroot, $\omega_\rho\beta_\rho$ is Galois equivariant, with $\beta_\rho$ either $1$ or $q^{\delta/2}$ for the relevant iterate $\delta$. Its absolute value determines $\beta_\rho$. The possibilities in GM, Theorem 4.5.1 and Tables 4.10–4.14 and Srinivasan–Vinroot, proof of Lemma 3.4, are fixed by $\sigma$. Hence the eigenvalue datum is unchanged. In an exceptional family of $E_7,E_8$ the common uniform projections occur in pairs (GM, discussion following Theorem 4.5.3). A finite action of odd prime-power order fixes each member of such a pair.

For the very twisted maps use Johansson, Proposition 3.1 and the explicit character calculations in the proof of Proposition 3.3, pp. 3–6. Our automorphism belongs to her group $\mathcal H$ with power exponent zero on the $p'$-roots. In $\,{}^2F_4$ the permutation on all 21 unipotent characters is trivial when $\zeta_{12}$ is fixed. In the only family of nonunipotent series there with a repeated degree, the pair on the $\,{}^2B_2$ centralizer side is fixed when $i$ is fixed. These character calculations do not require the conclusion of the relative Weyl group bijection for a particular Sylow torus. In $\,{}^2B_2$ and $\,{}^2G_2$ one can also use the degrees in GM, Table 4.15. Apart from the trivial and Steinberg characters, the equal-degree sets are pairs. In the Ree case, with field size $Q=3^{2f+1}\ge27$, the three degrees are proportional, with a common positive factor, to $Q+1-\sqrt{3Q}, Q+1+\sqrt{3Q},2(Q+1)$, which are distinct. The finite odd-order action fixes each pair pointwise. The other nonunipotent series have distinct degrees within each series, as in Johansson's proof of Proposition 3.1.

As a check, the two degree-14 rows of $Sz(8)$ take values in $\mathbb Q(i)$ and include $\pm2i$, whereas their normalized eigenvalues in GM, Table 4.15, have order eight. The proof uses only the odd-prime bound, without an exact-field reading of GM, Proposition 4.5.5. The exceptional universal cover of $Sz(8)$ was handled separately in Section 3.

For an ordinary Frobenius map, take a regular embedding $\mathbf H\hookrightarrow\widetilde{\mathbf H}$ with connected center on the right and compatible ordinary Frobenius, taking the identity if the center on the left is already connected. For the other cases one may use the construction in the proof of GM, Proposition 1.7.5. Denote the fixed points by $\widetilde H$. Lift $\chi$ to an irreducible $\widetilde\chi$ lying over it. By compatibility of rational series with regular embeddings, its label $\widetilde s$ can be chosen above $s$ under the dual epimorphism. For clarity, the compatibility follows by restricting Deligne–Lusztig characters from the tori in the larger group. A pair upstairs restricts to the pair with the projected semisimple label. Conversely take a torus character whose Deligne–Lusztig character contains $\chi$ with nonzero scalar product, and extend the torus character upstairs. Some irreducible constituent upstairs involves $\chi$ on restriction. We may take this one for $\widetilde\chi$. See [Geck–Malle, Sections 1.7 and 2.6, in particular Proposition 2.6.16](https://doi.org/10.1017/9781108779081).

We have $\widetilde s^k=\widetilde s z$ with $z$ in the rational points of the central kernel of the dual epimorphism. Write the Jordan parameter of $\widetilde\chi$ as $(\widetilde s,\rho)$. The centralizer is connected. The Galois rule gives the parameter $(\widetilde s^k,\rho^\sigma)$ for $\widetilde\chi^\sigma$. Here $\rho^\sigma=\rho$ by the unipotent assertion, and both parameters have the same centralizer. Central-twist compatibility therefore gives
\[
               \widetilde\chi^\sigma=\widetilde\chi\,\widehat z .
\]
These two compatibilities are for the same Jordan decomposition. See [Srinivasan–Vinroot, Theorem 5.1](https://arxiv.org/pdf/1808.07116) and [Schaeffer Fry–Taylor–Vinroot, Theorems 1.1 and 2.1(3)](https://arxiv.org/pdf/2310.00237). By duality for the quotient torus, $\widehat z$ factors through $\widetilde H/H$. Consequently $\sigma$ stabilizes the $\widetilde H$-orbit of $\chi$.

Here the connected center of $\widetilde{\mathbf H}$ gives connectedness of $C_{\widetilde{\mathbf H}^*}(\tilde s)$ by GM, Lemma 1.5.22 and the setting of Theorem 2.6.4. More precisely, the simply connected covering of the dual derived group is bijective on geometric points. This suffices even if it is inseparable. Indeed a semisimple lift to the product of the covering group and the connected central torus has connected centralizer there. A lift of an element commuting with $\tilde s$ has commutator in both the derived factor and the kernel, hence trivial on geometric points. Thus the connected centralizer surjects onto the required centralizer. Hence the fixed component group in Schaeffer Fry–Taylor–Vinroot, Theorem 1.1, is trivial, as required. Use their Lemma 6.4 for Galois equivariance and GM, Lemma 2.5.23, for the kernel of the twist. The argument has established stability of the set of constituents. Individual constituents still require an argument.

When the orbit has size prime to $p$, the $p$-power order of the finite action of $\sigma$ gives a fixed point. Commutation with conjugation gives pointwise fixation. In general we give a finite proof below. For comparison, one can use a Galois-stable transversal of the diagonal orbits when the Galois action is read on the relevant finite fields. [Ruhstorfer–Schaeffer Fry, Notation 5.1 and Lemma 6.6](https://arxiv.org/pdf/2509.02300) provide such a transversal for the simply connected groups in their setting, with $\ell=p$. Their $\sigma_j$ before Corollary B acts as ours. The order assertion is understood on finite cyclotomic fields. On their union $\sigma_j$ has infinite order, since its orders modulo $p^b$ are unbounded as $b$ grows. We do not invoke a finite-order assertion for that action. The unique chosen representative of a stable orbit is fixed, hence so are all its conjugates. In the two enlargements of Section 3 the regular embedding here is the identity.

One can also remove the nongeneric Sylow normalizers set aside before Section 5 of that paper, so the transversal is only used within its stated setting. For odd primes in the ordinary Frobenius case these exceptions are at $3$ in $G_2$ and in $\operatorname{SL}_3^\epsilon(q)$ with $v_3(q-\epsilon)=1$. See [Johansson, Section 5](https://arxiv.org/pdf/2110.10946). In $G_2$ the regular embedding is the identity. In the latter groups the determinant-one diagonal subgroup of cube roots together with a $3$-cycle has order $27$, which is the full $3$-part by the order formula. Every element of this Sylow subgroup has cube one. For nonidentity permutation part, the cube is scalar with scalar equal to the product of the three diagonal entries of the diagonal factor. Thus the exponent has $3$-part only $3$ and $a\ge2$ is impossible.

**Finite proof of the orbit step.** For completeness we give a proof independent of conventions about the infinite Galois group and the local Sylow normalizer exceptions. Only ordinary Frobenius and simple simply connected $\mathbf H$ remain. By §3 and GM, Remark 2.6.23(a), the orbit length divides $|Z(\mathbf H)^F|$. Only type $A$ or type $E_6$ at $3$ can have a nontrivial $p$-part.

In type $A$ take the standard linear or unitary embedding. Use [Ruhstorfer–Schaeffer Fry–Späth–Taylor, Theorem 5.6 and proof of Theorem 5.8, pp. 15–17](https://arxiv.org/pdf/2506.17123). For any $\tilde\chi$ there is a generalized Gelfand–Graev character $\Gamma$ of $H$ with $\langle\tilde\chi|_H,\Gamma\rangle=1$, by their induction construction. The defining prime $r$ is good in type $A$, and $\sigma$ fixes the $r$-th roots. Take the standard principal cocharacter $2\rho^\vee$ (the sum of positive coroots), invariant under the diagram action. In their Theorem 5.6 we can take $c=1$, so $\Gamma^\sigma=\Gamma$. Thus exactly one constituent of the stable restriction pairs nontrivially with $\Gamma$, and it is fixed. This works in both forms and imposes no degree hypothesis upstairs.

In type $E_6^\epsilon$ suppose $p=3$ and $3\mid q-\epsilon$. We spell out the degree and graph-automorphism argument of [Ruhstorfer–Schaeffer Fry, pp. 12–13](https://arxiv.org/pdf/2509.02300). In the adjoint dual choose a rational maximal torus $\mathbf T$ with $F^*$ acting as $\epsilon q$ on its character lattice. For the twisted form use the torus of type $w_0$, since the longest element times the graph automorphism is $-1$. The rational normalizer modulo $T=\mathbf T^{F^*}$ is the full Weyl group $W$ by Lang's theorem. The preimage of a Sylow $3$-subgroup of $W$ in that rational normalizer has the full $3$-part $3^{6b+4}$ of $|H^*|$, where $b=v_3(q-\epsilon)$, by the order formula in §5.3. Choose a Sylow subgroup there. It contains the normal subgroup $\mathbf T[3]$ and maps onto that Sylow subgroup of $W$.

By the degree divisibility in §3 we can conjugate $s$ itself to centralize this Sylow subgroup. Now $C_{\mathbf H^*}(\mathbf T[3])=\mathbf T$. Indeed every root is primitive in the adjoint character lattice, so the connected centralizer is the torus. A further component would induce a nontrivial Weyl element congruent to $I$ modulo $3$. Such an integral matrix cannot have finite order. For a prime order power of it write $I+3^u B$, $u\ge1$, $B\not\equiv0\bmod 3$. Raising to the prime order leaves a nonzero first term modulo $3^{u+1}$ for primes other than $3$, and modulo $3^{u+2}$ for $3$, a contradiction.

Thus $s\in T$ is fixed by the chosen Weyl Sylow subgroup. In Bourbaki numbering choose this subgroup to contain the three commuting Coxeter rotations of the $A_2$ arms left by deleting node $4$ of affine $E_6$. For each (outer, inner) pair $(u,v)=(\alpha_0,\alpha_2),(\alpha_1,\alpha_3),(\alpha_6,\alpha_5)$, where $\alpha_0$ is minus the highest root, the rotation $c=s_u s_v$ satisfies
\[
 (c-1)\alpha_4=u+v,\qquad (c-1)v=-u-2v .
\]
Consequently $u(s)=v(s)=1$. These six roots span an index-three sublattice, since the mark at $4$ is $3$. The two nonidentity possibilities for $s$ are interchanged by $w_0$, rational in the normalizer quotient, as $w_0\alpha_4=-\alpha_4$. For $s=1$ the component group is trivial. Hence all length-three orbits of $3'$-degree characters occur in the same rational series.

For a nonidentity possibility $\mathbf C^\circ$ has root system $A_2^3$, each factor split or each unitary according to $\epsilon$, since $F^*$ acts by $\epsilon q$ on the lattice. A length-three orbit forces $|A^{F^*}|=3$ by §3. The component group acts faithfully on the root diagram modulo the Weyl group of $\mathbf C^\circ$. Indeed one may choose representatives normalizing the torus and a base of the centralizer roots, and these roots span the rational character space. An order-three component must therefore cycle the factors. Under GM, §§2.6.14–2.6.21 (in particular [Lusztig, Proposition 8.1](https://www.numdam.org/item/AST_1988__168__157_0/)), the characters in the series of a fixed lift whose restrictions have length three correspond to component-fixed unipotent labels. This uses only the equivariance for self-twists and the degree formula. Each length-three orbit is obtained this way, since any two lifts differ by a central twist trivial on $H$. The three labels on the factors have to agree, as the unipotent degrees $1,q(q+\epsilon),q^3$ on each factor are distinct. Each constant triple gives at most one such orbit. The resulting degrees on $H$ are the same positive factor times the cubes of those three different degrees. Thus there is at most one length-three orbit of any given $3'$-degree.

The diagram involution commutes with the rational structure and acts by inversion on the order-three group of diagonal automorphisms modulo inner ones. Indeed this quotient identifies with $H^1(F,Z(\mathbf H))$ by Lang, and the involution interchanges the two minuscule weights representing opposite classes modulo the root lattice. It preserves degrees and diagonal orbit lengths, hence preserves each of the length-three orbits in question. Acting on a regular three-point set by an involution which inverts its translations, it fixes a unique point. As $\sigma$ commutes with this involution, it fixes that point of the stable orbit, and then the entire orbit. This completes the finite proof.

For the Suzuki and Ree groups use [Johansson, Proposition 3.1](https://arxiv.org/pdf/2110.10946) directly. It gives the Galois rule for their Steinberg maps. The Jordan parameter $(s,\rho)$ goes to $(s^k,\rho^\sigma)=(s,\rho)$. This does not require applying the ordinary Frobenius transversal result to an exceptional Steinberg map.

In every case $\chi^\sigma=\chi$. This proves (6) by (2). In particular $d\ge a\ge2$.


## 5. Centralizing the $p$-part

**Claim.** In the groups selected in Section 3, (5) and $d\ge2$ imply that
\[
                  \mathbf L^*=C_{\mathbf H^*}(y)              \tag{7}
\]
is a connected $F^*$-stable Levi subgroup, and $y\in Z^\circ(\mathbf L^*)$.

The final assertion follows once the Levi assertion is known. The dual groups in use have connected center and every Levi in them has connected center. For the adjoint groups the simple roots form a basis of the character lattice of a maximal torus. For the enlarged dual groups the root lattice has torsion-free quotient in that lattice. Thus in either instance the sublattice spanned by any subset of the simple roots is primitive. The central torus of the associated Levi is cut out by these roots.

For the enlarged groups, semisimple centralizers are connected by Steinberg's theorem on groups with simply connected derived group. In an adjoint simple group $\mathbf S$, let $\widehat{\mathbf S}\to\mathbf S$ denote the simply connected cover. Fix a lift $\widehat y$ of $y$. On $C_{\mathbf S}(y)$ the map $h\mapsto[\widehat h,\widehat y]$ is well defined, with values in the central kernel. It is a homomorphism and its image is killed by $p^d$, because $\widehat y^{p^d}$ is central. Its kernel is the image of the connected centralizer of $\widehat y$ and is exactly the identity component. Thus the component group is a $p$-group embedded in the center of the cover. For odd $p$ the only possibilities for a nonidentity component are type $A_{n-1}$ with $p\mid n$ and type $E_6$ with $p=3$. These arguments concern algebraic groups over the algebraic closure, and for the finite group the number of rational components can only decrease. See [Bonnafé, Sections 2–4](https://arxiv.org/pdf/math/0402276) for background on the centralizers.

### 5.1. Linear and unitary groups

In the enlarged case the dual group is general linear with split or unitary Frobenius. The centralizer is the product of the general linear groups on the eigenspaces, a Levi. In the remaining type $A$ case, $p\mid q-\epsilon$ and the rational dual group is projective linear or projective unitary. Use the standard diagonal torus, in an orthonormal basis in the unitary case. By (5) we can conjugate $y$ so that it centralizes the diagonal $p$-subgroup in the projective group. Indeed choose a Sylow subgroup containing that diagonal subgroup and conjugate a Sylow of the centralizer onto it.

For each coordinate, consider the image of a diagonal matrix with a primitive $p$-th root $\zeta$ there and ones elsewhere. A lift of $y$ conjugates this matrix to a scalar multiple of itself. The set $\{1,\zeta\}$ has trivial scalar stabilizer since $p$ is odd. Hence the lift preserves each coordinate line. We can scale its first entry to one, after which all entries are $p$-power roots in the cyclic group of order $q-\epsilon$. This follows either from the split or unitary diagonal model or from the Frobenius condition on the ratios.

Let $K$ be the scalars preserving this eigenvalue multiset. Then $K$ is cyclic of order $p^e$ for some $e\ge0$, since every such scalar is a ratio of eigenvalues. The map recording the scalar by which a conjugating matrix multiplies the diagonal lift gives component group $K$. The kernel is the product of the eigenspace groups modulo scalars, and each scalar in $K$ can be realized by permuting coordinates. If $e=0$ this proves (7).

Suppose $e>0$. On the distinct eigenvalues $K$ acts freely. Let $m_1,\ldots,m_\ell$ be the positive multiplicities of representatives of its orbits. Then $n=p^e\sum_i m_i$. Write $V(n)=v_p(n!)$ and $b=v_p(q-\epsilon)$. The split and unitary order formulas and lifting the exponent give
\[
 v_p(|\operatorname{GL}^{\epsilon}_n(q)|)
           =\sum_{i=1}^n v_p(q^i-\epsilon^i)=nb+V(n).
\]
All eigenspaces are coordinate spaces. The connected centralizer on fixed points has order $\prod_i|\operatorname{GL}^{\epsilon}_{m_i}(q)|^{p^e}/(q-\epsilon)$, by Lang's theorem on the quotient by the scalars. The same denominator occurs for the ambient projective group. Allowing for at most $p^e$ components, (5) gives
\[
                   V(n)\le p^e\sum_i V(m_i)+e.                \tag{8}
\]
On the other hand $V$ is superadditive by integrality of binomial coefficients. For $m>0$,
\[
 V(pm)=m+V(m)\ge pV(m)+1
\]
because $m-(p-1)V(m)$ is the positive base-$p$ digit sum. Iterating yields $V(p^e m)\ge p^e V(m)+1+p+\cdots+p^{e-1}\ge p^e V(m)+2e-1$. Together these give $\ell(2e-1)\le e$ in (8), forcing $e=\ell=1$. A single orbit of $p$ eigenvalues differing by $p$-th roots means the $p$-th power of the lift is scalar. This contradicts $d\ge2$ and proves (7) in type $A$. The arithmetic deduction from (8) is checked in `TypeA.lean`.


### 5.2. The geometric reduction in other types

First work in the adjoint simple group $\mathbf S$. Write $\bar y=y$ there, or use the image of $y$ for enlarged $E_6$. In the latter case $o(\bar y)=p^d$, since the rational kernel has order prime to $p$. Put
\[
    \mathbf D=C^\circ_{\mathbf S}(\bar y),\qquad
    \mathbf M=C_{\mathbf S}(Z^\circ(\mathbf D)).
\]
The centralizer of a torus is a Levi. We have $\bar y\in\mathbf D\le\mathbf M$ since $\bar y$ lies in a maximal torus of $\mathbf S$ contained in $\mathbf D$. Moreover $Z^\circ(\mathbf M)=Z^\circ(\mathbf D)$. One inclusion follows from the definition of $\mathbf M$. For the other, $Z^\circ(\mathbf M)$ is a connected subgroup centralizing $\bar y$ and commuting with $\mathbf D$.

Project to the simple factors of $\mathbf M/Z(\mathbf M)$. In each, the image of $\bar y$ is **isolated**, meaning its connected centralizer is not contained in any proper Levi of the factor. Indeed the centralizer roots in $\mathbf M$ are precisely the roots of $\mathbf D$, determined by the test $\alpha(\bar y)=1$. This test is unchanged in the adjoint factors. The equality of connected centers implies equality of semisimple ranks of $\mathbf M$ and $\mathbf D$, so the centralizer roots span each factor. This also explains why the test here uses isolated elements and not the larger set of quasi-isolated elements.

Use the isolated-element classification in [Bonnafé, Theorems 4.6 and 5.1, Tables I and III](https://arxiv.org/pdf/math/0402276). In a simple adjoint factor an isolated element has order a mark of the extended Dynkin diagram, namely a coefficient of the highest root or the extra mark $1$. Its connected centralizer diagram is obtained by deleting the corresponding node. No mark exceeds $6$. Since $p^d\ge9$, $\mathbf M$ is proper in $\mathbf S$, for otherwise $\bar y$ itself would be isolated. If every projection is trivial, $\bar y$ is central in $\mathbf M$, hence $\mathbf D=\mathbf M$.

In types $B,C,D$ every mark is at most $2$, including all Levi factors. For the exceptional types the following are the maxima. The last column ranges over individual simple components in all proper Levi diagrams.

| Type | Full diagram | Proper diagrams |
|---|---:|---:|
| $G_2$ | 3 | 1 |
| $F_4$ | 4 | 2 |
| $E_6$ | 3 | 2 |
| $E_7$ | 4 | 3 |
| $E_8$ | 6 | 4 |

Thus a nontrivial projection in a proper Levi is possible here only for $p=3$ in an $E_6$ or $E_7$ component of a Levi of $E_7$ or $E_8$. The following table lists all possibilities with such a projection. The notation gives the semisimple types only.

| $\mathbf S$ | $\mathbf M$ | $\mathbf D$ | $v_3(\lvert W(\mathbf D)\rvert)$ |
|---|---|---|---:|
| $E_7$ or $E_8$ | $E_6$ | $A_2^3$ | 3 |
| $E_8$ | $A_1 E_6$ | $A_1 A_2^3$ | 3 |
| $E_8$ | $E_7$ | $A_2 A_5$ | 3 |

For example deleting a node of mark $3$ in extended $E_6$ gives three copies of $A_2$. The table and the maxima above can be reproduced by `root_check.py`, which generates each root system by simple reflections and examines every proper subset of its simple roots.

At this stage in enlarged $E_6$ we have $\mathbf D=\mathbf M$. The centralizer upstairs is connected, and its image is $\mathbf D$. In detail, the connected preimage of $\mathbf D$ under the central torus quotient centralizes $y$, since commutators with $y$ in the kernel lie in its finite $p^d$-torsion. The preimage is connected since the kernel and $\mathbf D$ are connected. Conversely the connected centralizer maps into $\mathbf D$. Thus the centralizer is the full preimage of a Levi, a Levi.

In the adjoint cases the component calculation at the start of Section 5 proves connectedness except possibly in $E_6$ at $3$. We still have to exclude that case with $3\mid q-\epsilon$ and the three rows of the last table.

### 5.3. Excluding the residual cases by the Sylow order

In these remaining cases $p=3$. Let $\delta\in\{1,-1\}$ satisfy $q\equiv\delta\bmod 3$, and set $b=v_3(q-\delta)$. In adjoint $E_6$ under consideration $\epsilon=\delta$. For the ambient groups of rank $R$ the fixed point orders have valuations
\[
 \begin{array}{c|c|l}
  \text{type}&v_3(|\mathbf S^{F^*}|)&\text{fundamental degrees}\\\hline
  E_6^\delta&6b+4 &2,5,6,8,9,12\\
  E_7&7b+4 &2,6,8,10,12,14,18\\
  E_8&8b+5 &2,8,12,14,18,20,24,30 .
 \end{array}
\]
Indeed each factor $q^i-\delta^i$ contributes $b+v_3(i)$. We use the usual order formulas for the algebraic fixed point groups, before any quotient to a finite simple group. See [Geck–Malle, Sections 1.5–1.6](https://doi.org/10.1017/9781108779081).

For each $\mathbf D$ still at issue, all simple components are of type $A$ or $D$. This includes the proper Levis in $E_6$. We claim
\[
       v_3(|\mathbf D^{F^*}|)\le Rb+v_3(|W(\mathbf D)|).       \tag{9}
\]
To check this for all possible rational structures, pass by a central isogeny to the product of the connected central torus and the simply connected factors. Fixed point **orders** are unchanged. On the finite central kernel the kernel and cokernel of $F^*-1$ have equal size, and Lang's theorem gives the fixed point comparison. A torus of dimension $h$ contributes at most $hb$. Its order is a product of $\Phi_j(q)$ with sum of degrees $h$, and $v_3(\Phi_j(q))$ is either $0$, $1$ or $b$, by lifting the exponent.

An orbit of $k$ simple components contributes one factor with field size $Q=q^k$ and a possible diagram twist. For type $A$ or $D$ apart from triality, the prime-to-$r$ factors are $Q^i\pm1$ for the fundamental degrees $i$. Those divisible by $3$ have valuation $b+v_3(k)+v_3(i)\le kb+v_3(i)$. The sum of the degree valuations for one component is the valuation of its Weyl group order, and the $k$ copies give at least as large a bound. For triality $D_4$ the factors are $Q^2-1,Q^6-1,Q^8+Q^4+1$. The last has valuation $1$ and the total is $2(b+v_3(k))+2\le4kb+1$, as required. This proves (9).

In $E_6$, a proper Levi has Weyl group order of $3$-valuation at most $2$ (enumerate the rank-five deletions, or see `root_results.json`). Even adding $1$ for the possible component group gives at most $6b+3$, too small for (5). In $E_7,E_8$ the last table gives valuation $3$, and there is no component factor. The bound is at most $Rb+3$, again too small. This eliminates all remaining obstructions. Stability under $F^*$ follows because $y$ is rational. This proves (7).


## 6. Detecting the level on the Sylow subgroup

### 6.1. Factoring the parameter

Let $\mathbf L$ be a rational Levi dual to $\mathbf L^*$ in (7), and $L=\mathbf L^F$. The parabolic defining the induction need not be rational. We have
\[
            C_{\mathbf H^*}(s)\ \le\ C_{\mathbf H^*}(y)=\mathbf L^*
\]
for the **full** algebraic centralizer, because $y$ is a power of $s$. In particular the full finite centralizer is contained in $L^*$. Use [GM, Theorem 3.3.22, p. 246](https://doi.org/10.1017/9781108779081), in the Steinberg-map setting of §3.3. Section 3.3 takes $F$ to be a Steinberg endomorphism, and the paragraph after the theorem explicitly includes arbitrary such maps. Its first assertion gives the bijection from $\mathcal E(L,s)$ to $\mathcal E(H,s)$ by $\varepsilon_H\varepsilon_L R_L^H$. We use only containment. The algebraic centralizer of $s$ can still be disconnected. Here $\varepsilon_X=(-1)^{\operatorname{rk}_F\mathbf X}$ uses the relative $F$-rank in GM, Definition 2.2.11, including for very twisted maps. Factoring off a central twist in $L$ gives
\[
 \chi=\varepsilon_H\varepsilon_L R_L^H(\lambda\psi),\qquad
     \psi\in\mathcal E(L,t),\quad
     \lambda=\widehat y\in\operatorname{Irr}(L),\quad
     \lambda(1)=1,\quad o(\lambda)=p^d.                       \tag{10}
\]
Indeed $t\in L^*$, $y\in Z^\circ(\mathbf L^*)^{F^*}$. By [GM, Propositions 2.5.20–2.5.21](https://doi.org/10.1017/9781108779081) the rational dual center identifies as a group with the linear characters trivial on unipotents. Multiplication by $\widehat y$ carries a Deligne–Lusztig torus character with parameter $t$ to one with parameter $yt$, for the same torus. Taking scalar products, and using the inverse twist for the converse, gives a bijection $\mathcal E(L,t)\to\mathcal E(L,yt)$. In particular this holds when $t\ne1$. The isomorphism preserves order. Equivalently the dual of $\mathbf L/[\mathbf L,\mathbf L]$ is $Z^\circ(\mathbf L^*)$, and $L$ surjects onto the rational points of this quotient torus by Lang's theorem.

### 6.2. The part of order prime to $p$

For $x\in L$ a $p$-element, I claim
\[
                              \psi(x)\in\mathbb Q.             \tag{11}
\]
Such $x$ is semisimple. We can use [GM, Proposition 2.2.18](https://doi.org/10.1017/9781108779081) directly. This is the semisimple-value formula from [Deligne–Lusztig, Corollary 7.6](https://annals.math.princeton.edu/1976/103-1/p03). To display its normalization, we give the class-indicator argument. Compare [Digne–Michel, Chapter 10](https://doi.org/10.1017/9781108673655.012) and [Digne–Michel, Proposition 6.4](https://msp.org/pjm/2015/279-1/pjm-v279-n1-p10-s.pdf).

Put $\mathbf C=C_{\mathbf L}(x)$ and $C=\mathbf C^F$. The algebraic centralizer is connected since the derived group of a Levi of our $\mathbf H$ is simply connected. All rational maximal tori of $\mathbf C$ contain $x$, which is central in $\mathbf C$. For each such torus write $T=\mathbf T^F$ and let $e_x^T$ be the indicator of the single element $x$ in $T$. Consider the sum over **all** $F$-stable maximal tori in $\mathbf C$
\[
                   U=\sum_{\mathbf T}\varepsilon_T |T|
                                      R_T^L(e_x^T).
\]
By the torus character formula $U$ vanishes unless the semisimple part is $L$-conjugate to $x$. At $xu$, $u$ unipotent in $C$, only conjugators in $C$ contribute to $R_T^L(e_x^T)$. Each of the $|C|$ terms has Green function $Q_T^C(u)=R_T^C(1)(u)$ and torus factor $e_x^T(x)=1$. The denominator is $|C|$, so $R_T^L(e_x^T)(xu)=Q_T^C(u)$. Thus
\[
 U(xu)=\sum_{\mathbf T}\varepsilon_T |T| Q_T^C(u)
                =\varepsilon_C |C|\operatorname{St}_C(u).
\]
For the last equality, each rational torus class contributes $|C|/(|T|\,|W(\mathbf C,\mathbf T)^F|)$ actual tori. The resulting sum over torus classes is the standard alternating Weyl group average for the Steinberg character. This derivation uses only the torus formula and the Steinberg expansion, valid also for the Suzuki and Ree maps. Since Steinberg vanishes on nonidentity unipotent elements and $\operatorname{St}_C(1)=|C|_r$, $U$ is a nonzero rational multiple of the required class indicator.

Finally expand $e_x^T=|T|^{-1}\sum_{\theta\in\operatorname{Irr}(T)}\overline{\theta(x)}\theta$. Only those $R_T^L(\theta)$ with nonzero scalar product with $\psi$ matter. For them the dual torus parameter is conjugate to $t$, so $o(\theta)=o(t)$ is prime to $p$ and $\theta(x)=1$. The scalar products with these virtual characters are integers. Thus the scalar product of $\psi$ with $U$ is rational. As $U$ is a nonzero rational multiple of the class indicator, this proves (11). In particular this step does not assume that $\psi$ itself is uniform.


### 6.3. Passing to ordinary induction

Use the identity
\[
 \varepsilon_H\operatorname{St}_H R_L^H(\varphi)
       =\varepsilon_L\operatorname{Ind}_L^H(\operatorname{St}_L\varphi).
                                                               \tag{12}
\]
This is GM, Corollary 3.4.11, p. 252, extended by linearity. Section 3.4 retains the Steinberg endomorphism of §3.3. The values of the Steinberg character used here and in §6.2 are GM, Proposition 3.4.10. For ordinary Frobenius the identity is also [Digne–Michel, Corollary 5.2, p. 216](https://msp.org/pjm/2015/279-1/pjm-v279-n1-p10-s.pdf) specialized to connected groups. Both sides vanish on elements with nontrivial unipotent part. We give the calculation on semisimple elements, including the identity, using [GM, Theorem 3.3.12 and Proposition 3.3.18](https://doi.org/10.1017/9781108779081). These character and degree formulas apply to Steinberg maps, also when the parabolic with Levi $\mathbf L$ is not $F$-stable. Fix any such parabolic throughout. Compare the formula at the start of [Hung, §4](https://arxiv.org/pdf/2608.17871).

For semisimple $x\in H$, let $A=C^\circ_{\mathbf H}(x)^F$. For each $g\in H$ with $g^{-1}xg\in L$, write $B=C^\circ_{g\mathbf Lg^{-1}}(x)^F$. The corresponding algebraic group for $B$ is a Levi of the one for $A$, by centralizing the torus specifying $g\mathbf Lg^{-1}$ inside the connected centralizer of $x$. In detail, the defining connected torus lies in $C^\circ_{\mathbf H}(x)$ since it commutes with $x$, and its centralizer there is connected. The parabolic used inside this centralizer is obtained by intersecting the conjugate parabolic with the connected centralizer (equivalently use the same defining cocharacter). The contribution of $g$ to $R_L^H(\varphi)(x)$ is
\[
 \frac{|B|}{|L||A|}
       \sum_{v\in B_{\rm uni}} Q_B^A(1,v^{-1})\varphi(g^{-1}xvg)
 =\frac{|B|}{|L||A|}\,\varepsilon_A\varepsilon_B
       \frac{|A|_{r'}}{|B|_{r'}}\varphi(g^{-1}xg).
\]
In fact the sum is $R_B^A(f)(1)$ for the class function $f(v)=\varphi(g^{-1}xvg)$ on $B$, by the same formula at $1$. The equality is the degree formula extended by linearity. Multiplying by $\varepsilon_H\operatorname{St}_H(x)=\varepsilon_A|A|_r$ leaves exactly $\varepsilon_B|B|_r\varphi(g^{-1}xg)/|L|$, the term in the ordinary induction on the right of (12). Hence (12) holds everywhere we use it.

### 6.4. Finishing the argument

By (10) and (12), on all $p$-elements including $1$,
\[
       \operatorname{St}_H\chi
             =\operatorname{Ind}_L^H(\lambda\,\operatorname{St}_L\psi).
                                                               \tag{13}
\]
At $1$ this says $|H|_r\chi(1)=[H:L]|L|_r\psi(1)$. It follows that $p\nmid[H:L]\psi(1)$. Choose $P\in\operatorname{Syl}_p(L)$, also Sylow in $H$. The restriction of $\lambda$ to $P$ still has order $p^d$, since $P$ maps onto the $p$-group image of $\lambda$. By (11), $\beta=(\operatorname{St}_L\psi)|_P$ is rational-valued. Equations (4), (3) and (13) now give
\[
 \begin{aligned}
   N_d((\operatorname{St}_H\chi)|_P)
     &\equiv [H:L]\,N_d((\lambda|_P)\beta)\\
     &\equiv [H:L]\,|L|_r\,\psi(1)\not\equiv0\pmod p.
 \end{aligned}
\]
By detection in Section 2, some $g\in P$ has $(\operatorname{St}_H\chi)(g)$ moved by $\sigma_{d-1}$. The Steinberg value is rational, so $\chi(g)$ is moved. Consequently $a\ge d$ by (2). We already had $d\ge a$ from (6), so $d=a$. This gives (1) at this very $g$. Applying the descent of Section 3 and the degree equivalence of Section 1 yields the stated B3 conclusion. $\square$


## 7. Computational search and attempts to falsify the argument

### 7.1. Ordinary character tables

I used GAP 4.12.1 and CTblLib 1.3.9. The input is the set returned by `AllCharacterTableNames(IsQuasisimple,true)` in this version. A table identifier need not represent a new isomorphism type. The search is exhaustive over the returned tables and their ordinary rows, with no claim that this covers every group up to a specified order.

`explore.g` checks class sizes, the sum of degree squares, equality of the row and column counts, and that there is just one linear character and the center is proper. For every nontrivial irreducible it checks that every class having character value equal to the degree is central. This is the kernel test by unitarity. Every proper normal subgroup lies in the kernel of a nontrivial irreducible of the quotient, so these tests check the required group properties relative to the tables. The routine also checks each value conductor against its element order and the row conductor against their least common multiple.

For each $a\ge2$, including controls where $p$ divides the degree, the export `tables.jsonl` gives an entry attaining the global $p$-part and every $p$-element entry, as integer coefficient vectors in roots of unity. `explore.py` uses no GAP functions. It reduces the vectors in a product of prime-power power bases by the Chinese remainder theorem and the relations $\Phi_{\ell^e}(X)=\sum_{i=0}^{\ell-1} X^{i\ell^{e-1}}$. It verifies movement of the global entry under an automorphism fixing the preceding level and all prime-to-$p$ roots. For each local value it counts the full Galois stabilizer and includes the index from the entry's cyclotomic field up to $Q_{p^a}$. The list of good classes must agree exactly with GAP's separate automorphism test. The table data and the global conductor upper bounds are inputs from GAP. The Python check does not reconstruct the representations.

| Quantity | Count |
|---|---:|
| Table identifiers | 322 |
| Ordinary irreducible rows | 34,640 |
| Eligible triples of table, row and odd prime dividing group order | 46,998 |
| Eligible triples with $a\le1$ | 46,406 |
| Eligible triples with $a\ge2$ | 592 |
| Of these with a verified witness | 592 |
| Table identifiers giving these 592 triples | 30 |
| Failures among 1,257 controls with $a\ge2$ and $p\mid\chi(1)$ | 511 |

An odd prime outside the group order always has $a=0$. The nontrivial tests break down as follows.

| $p^a$ | $9$ | $27$ | $25$ | $49$ | $121$ |
|---|---:|---:|---:|---:|---:|
| Eligible tests | 165 | 45 | 240 | 21 | 121 |

Selecting a witness by least element order, then least index, then table column, the field indices $2,4,5,10$ occur respectively $281,190,44,77$ times. Two useful stress tests resulted.

* **Restricting the search to order at most $p^a$ would miss 15 witnesses.** There are three rows of degree 52 in `L2(53)`, six of degree 106 in `L2(107)` and six of degree 110 in `L2(109)`, with $p=3$ and conductor $9$. Their minimum witness order is $27$.
* **The degree hypothesis matters.** In `L6(2)` row 21, $p=3$, $\chi(1)=9765$, $c(\chi)=63$, and class 55 of order 63 already carries the factor 9 in the conductor. Every $3$-element gives index 6 in $Q_9$. This reproduces the obstruction outside B3 mentioned by [Navarro–Tiep, immediately after Conjecture B3](https://doi.org/10.1017/fmp.2021.1).

### 7.2. Direct tests with nonabelian Sylow subgroups

I separately tested (3), (4) and (13) on a family where neither character tables nor an abelian Sylow assumption are needed. Let $H=\operatorname{SL}_{p+1}(q)$, $K=(q-1)_p\ge p^2$, with $q$ prime. Fix $z$ of order $K$ in $\mathbb F_q^\times$ and a linear character $\theta$ of order $K$ sending $z$ to $\zeta_K$. Induce the character of the stabilizer of a line obtained by applying $\theta$ to its action on that line. The result $\chi$ has degree $[p+1]_q=(q^{p+1}-1)/(q-1)$, prime to $p$. It is irreducible by the Mackey inner product formula. The group is transitive on ordered pairs of distinct lines, and on their common stabilizer the two line characters differ, as seen on a diagonal matrix with entries $z,1,z^{-1},1,\ldots,1$. Thus the identity double coset is the only contribution to the norm. The scalar action of the center is trivial, since the order of its image under the line character divides both $K$ and $p+1$.

For the Levi $L$ preserving the chosen line and a complementary hyperplane, $\lambda$ is the same line character on $L$ and $\psi=1$. The Sylow subgroup used consists of diagonal matrices with entries
\[
                z^{a_1},\ldots,z^{a_p}, z^{-S},
           \qquad S=\sum a_i\bmod K,
\]
times the $j$-th power of a $p$-cycle on the first $p$ coordinates. Its order is $pK^p$ by the group order formula. Its abelianization has coordinates $(S,j)$, since the differences of a coordinate and its cyclic shift generate the sum-zero subgroup. On an element of this subgroup each split eigenspace of dimension $m$ gives $[m]_q$ fixed lines, each with $q^{m-1}$ invariant complements. The Steinberg value changes by that same factor $q^{m-1}$ on removing one such line. When $j\ne0$ the first block has polynomial $X^p-z^S$, split or irreducible according as $p\mid S$ or not. In the latter case adjoining a root gives a nontrivial extension with Galois group contained in $\mu_p$, hence of degree $p$.

`local_check.py` groups permutations of the diagonal exponents with their exact multinomial weights, and groups the nonidentity cyclic powers by $(S,j)$. It checks the induced value identity for each eigenspace pattern. It takes the full Fourier sum for each linear character of the Sylow subgroup in $\mathbb Z[X]/(\Phi_K)$, and checks integrality and nonnegativity of every multiplicity. The following are the resulting high-order counts, with $K=p^d$.

| $(p,q)$ | $K$ | $\lvert P\rvert$ | $N_d((\lambda\operatorname{St}_L)\vert_P)$ | $N_d((\operatorname{St}_H\chi)\vert_P)$ |
|---|---:|---:|---:|---:|
| $(3,19)$ | 9 | 2,187 | 259 | 2,803,403,473 |
| $(3,109)$ | 27 | 59,049 | 5,341 | 2,004,575,578,090,225 |
| $(5,101)$ | 25 | 48,828,125 | 1,413,916,592,343,801 | 25,239,386,938,297,871,689,481,020,656,435,301 |

For each example, $\operatorname{diag}(z,1,\ldots,1,z^{-1})$ has character value $[p-1]_q+\zeta_K+\zeta_K^{-1}$. Its stabilizer consists of $\pm1\bmod K$, giving index 2. All values are sums of $K$-th roots by the fixed-line formula, so these witnesses also establish $p^a=K$. The examples test the mechanism in the case of a rational parabolic. They do not test the general Lusztig induction theorem for nonsplit Levis.

### 7.3. Root arithmetic

`root_check.py` generated 12, 48, 72, 126 and 240 roots in the five exceptional systems in Section 5.2. It checked 3, 15, 63, 127 and 255 proper subsets of simple roots respectively, including the empty subsets. It obtained exactly the residual patterns in that section. It also checked the three ambient valuation formulas for every integer $2\le q\le1000$ coprime to 3, using the sign appropriate to $q$. The proof for arbitrary $q$ is the lifting-the-exponent computation in Section 5.3. The script does not prove the classification of isolated elements.


## 8. Formal coverage and reproducibility

### What Lean verifies

All three proof files are standalone checks against the supplied Lean 4.36.0 repository. The copied definitions in `Reduction.lean` and the left side of `b3_iff_escape` agree with the source. The untouched source `original.lean` is only used as text for comparison.

* `Reduction.lean` proves conductor existence from the trace, the requisite cyclotomic intersection, containment for every $p$-element, the $a=1$ case, the index criterion for $a\ge2$, and the equivalence of the full target with (1) in that range. For `inner_count_dvd` the group of field automorphisms fixing the preceding level acts on pairs consisting of a linear character with a value outside that level and a copy number. Its order is $p$. The inner product identities preserve the multiplicities, and Galois correspondence rules out fixed points. The theorem `witness_of_linear_count` derives the exact B3 conclusion given a homomorphism whose image consists of $p$-elements, a rational weight, the multiplicity identities and the count prime to $p$. It does not assume irreducibility or quasi-simplicity for that implication.
* In the same file, `high_value_iff_order` identifies the condition used by `HighCopies` with exact order $p^{b+2}$ for linear characters of a $p$-group valued in $Q_{p^{b+2}}$. Every complex linear character of that order takes values in this field because those values are $p^{b+2}$-th roots of unity.
* `LocalCounts.lean` checks the twist, fixed-layer and translation counts of Section 2 for finite sets of copies labeled in a commutative group. The compatible action and its power bound are explicit hypotheses. Constructing these actions from the representation theory is a paper step.
* `TypeA.lean` proves the factorial valuation inequalities and the deduction $e=\ell=1$ from (8) for arbitrary lists of positive multiplicities.

The three files leave the right side of `b3_iff_escape` as a mathematical obligation. The classification, Jordan and Galois results, centralizer argument, representation-theoretic induction identities and their application to furnish the count are paper steps. The [expanded axiom checks](lean_summary.json) cover all 34 auxiliary theorems.

### Reproducing the checks

From this directory, with GAP 4.12.1, CTblLib 1.3.9 and Python 3.10 or later, run the following sequentially in a working copy. Set `OMP_NUM_THREADS`, `MKL_NUM_THREADS`, `OPENBLAS_NUM_THREADS` and `NUMEXPR_NUM_THREADS` to 2. Keep Python assertions enabled.

```text
gap -A -q -b -T --quitonbreak explore.g
gap -A -q -b -T --quitonbreak independent.g
python explore.py
python root_check.py
python local_check.py
python crosscheck.py
python verify_lean.py PATH_TO_FORMAL_CONJECTURES OUTPUT_DIRECTORY
```

The GAP runs must reach their final `DONE` and `PASS` messages respectively. The second run computes the action on classes separately modulo each class order, without using character conductors. `crosscheck.py` compares the two exports and regenerates `cover_inventory.json`. `root_check.py` writes to standard output. The Lean checker uses the supplied project's toolchain, runs `lake env lean -j2` on each unmodified proof file and on a copy with an axiom query appended for each theorem, and writes the results under the chosen output directory. The comparison file `original.lean` retains the official unproved statement and is excluded from the proof runs.
