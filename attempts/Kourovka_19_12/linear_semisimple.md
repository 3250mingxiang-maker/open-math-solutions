# Semisimple multipliers on a linear proportion of the space

**Round 3 theorem (paper proof).** Suppose a target in \(\mathrm{PSL}_n(q)\) has a semisimple lift \(D\in\mathrm{SL}_n(q)\) whose eigenvalue multiset over the algebraic closure is invariant under inversion. Write \(\operatorname{rank}(D-I)=2k>0\). The multiplicity of \(-1\) in odd characteristic is \(2l\), even by the determinant condition. Set \(l=0\) in characteristic two and \(t=k-l\). The original inequality holds for every normal subset in each indicated range.

| Eigenvalues away from 1 | Sufficient dimension |
|---|---:|
| \(l=0\), every \(\lambda+\lambda^{-1}\) in the ground field | \(n\ge 9k-5\) |
| \(l=0\), unrestricted traces | \(n\ge 11k-7\) |
| \(t=0\) | \(n\ge 14k-4\) |
| Both kinds | \(n\ge 15k-5\) |

This allows ranks proportional to \(n\), arbitrary repetitions and irreducible factors of unbounded degree. The field is unrestricted. By semisimplicity, inversion invariance is equivalent to similarity to the inverse over the ground field.

**Trace fields.** Write the lift up to similarity as
\[
 D=I_{n-2k}\oplus(-I_2)^{\oplus l}\oplus
             \bigoplus_{j=1}^{a_0}\operatorname{Res}_{E_j/\mathbb F_q} U_j ,
 \qquad U_j\in\mathrm{SL}_2(E_j),\qquad \sum_j [E_j:\mathbb F_q]=t .
\]
Here \(\operatorname{Res}\) means regarding an \(E_j\)-linear map as a ground-field linear map. To obtain one summand, choose an eigenvalue \(\lambda\ne\pm1\), put \(\tau=\lambda+\lambda^{-1}\) and \(E=\mathbb F_q(\tau)\), and take the companion of \(X^2-\tau X+1\) over \(E\). Its roots are distinct. On restriction its eigenvalues are the pairs of roots for the distinct Frobenius conjugates of \(\tau\), since the embeddings of a finite field separate the summands over the algebraic closure. No two pairs share a root, which would determine the trace. These are exactly the orbit of \(\lambda\) under Frobenius and inversion. Remove one of each and repeat. Each restricted summand is similar to its inverse. We refer to their direct sum as the reciprocal part.

Use the symmetric **ordinary** orbit graph of [linear_unipotent.md, §1](linear_unipotent.md). Indeed \(D\) is similar to its inverse and its singleton 1-block makes its full linear class unsplit. Thus it suffices to send all orbits without a self-edge injectively to neighboring orbits of at least their weight. We use elementary-divisor multisets of determinant-one matrices, taken modulo central scaling. The elementary divisor of a singleton \([a]\) is \(X-a\). A primary summand of dimension two is either \(J_2(a)\) or an irreducible quadratic companion. A *cyclic* summand of dimension two can also be a pair of different singletons.

## 1. Producing many blocks in one ratio

**Cyclic windows.** Suppose \(x\) admits \(k\) triples \(w_i,xw_i,x^2w_i\) of vectors independent all together. They can come from several different cyclic summands. On \(l\) triples use the negative construction below. On the other \(t\), put the starting columns into \(W\) and set \(U=xW\). Take \(T\) on \(\mathbb F_q^t\) to be the direct sum of multiplications by the traces \(\tau_j\) on \(E_j\). Identify the columns with a choice of ground-field bases in these fields. Prescribe
\[
 FW=I_t,\qquad FU=0,\qquad FxU=B=2I_t-T .
\]
Set \(F=0\) on the negative triples and on a complementary basis. With \(H=I+UF\), on the span of \(W,U\) the ratio \(x^{-1}H^{-1}xH\) restricts to
\[
 \begin{pmatrix}I&-B\\0&I\end{pmatrix}
 \begin{pmatrix}I&0\\I&I\end{pmatrix}
    =\begin{pmatrix}I-B&-B\\ I&I\end{pmatrix}.
\]
The formula follows by \(FU=0\), as in [the window argument](linear_unipotent.md). Over each \(E_j\) this is a two-by-two matrix of determinant one and trace \(\tau_j\), hence similar there to \(U_j\).

For a negative triple put \(u_i=xw_i\), and add \(u_i f_i\) to \(H\), where \(f_i\) is supported at \(u_i\) with value \(-2\). This factor \(I+u_i f_i\) is its own inverse. Its conjugate by \(x\), in the order \(x^{-1}(I+u_i f_i)x\), equals \(I+w_i f_i x\). The product acts by \(-I\) on the corresponding plane. The constructions do not interfere on the indicated planes, because the negative functionals vanish on all reciprocal triples and on each other's triples, while the reciprocal rows vanish on the negative triples. The deviation of the entire ratio maps into the sum of the planes and is invertible there, so its kernel provides a fixed complement. For exclusively negative pairs use \(w_i=e_{2i-1}\) in each cyclic power basis numbered from 1. Overlap occurs only at odd positions where the functionals vanish. This gives capacity \(\lfloor(d-1)/2\rfloor\) for a cyclic summand of dimension \(d\).

**Repeated two-spaces.** Any \(t\) identical copies of a cyclic two-space can realize the **whole reciprocal part** in a self-edge. Group the copies in numbers \([E_j:\mathbb F_q]\). Each such group is the restriction of the same two-by-two matrix over \(E_j\). It remains nonscalar there, so [§3.1 of the rank-two proof](linear_rank_two.md#31-nonscalar-u-with-no-eigenvalue-1) over \(E_j\) gives a self-edge with multiplier \(U_j\). The possible trace \(-2\) exception is excluded by construction. Restricting both matrices and their conjugator to the ground field proves the assertion. The same argument works on the reciprocal part itself multiplied by a scalar, using each cyclic \(aU_j\) over its own field as the input.

**Dimension count.** Apply these facts to the descending invariant factors of a loopless orbit. By the window construction the sum of \(\lfloor d/3\rfloor\) over factors of degree \(d\ge3\) is at most \(k-1\). Since \(d\le5\lfloor d/3\rfloor\), these factors use at most \(5(k-1)\) dimensions, or \(4(k-1)\) for negative pairs alone using their improved capacity. All invariant factors of degree two coincide by divisibility, and any linear tail must divide them. Hence the factors of degrees one and two together give at most two elementary types.

If \(l=0\), there are at most \(k-1\) invariant factors of degree two by the repeated two-space construction. Therefore the total mass of all factors of degree at least two is at most \(7(k-1)\). If all traces are rational over the ground field we can also combine individual degree-two factors and individual triples in arbitrary numbers to realize the reciprocal part. In this case the mass of all factors of degree at least two is at most \(5(k-1)\).

## 2. Only the reciprocal part moves

Let \(l=0\). At least \(4k\) dimensions remain in linear invariant factors, necessarily all \(X-a\) for one \(a\). Replace \(2k\) such singletons by the elementary divisors of
\[
                         R_a=\bigoplus_{j=1}^{a_0}\operatorname{Res}_{E_j/\mathbb F_q}(a U_j) .
\]
This is an edge by multiplication. Both orbit weights are one because singletons remain. Align any two coinciding outputs by central scaling, which also transports the chosen eigenvalues. A known \(a\) uniquely recovers the input. For different marks \(a,b\) the output contains at least \(2k\) singletons at \(b\). At most \(k\) came from \(R_a\), since the reciprocal part consists of pairs with distinct entries, including after restriction. The input marked \(a\) therefore has \(k\) disjoint pairs of singletons at \(a,b\). These are cyclic two-spaces and give a self-edge by §1, a contradiction. This proves the two bounds for this case.

## 3. When negative pairs occur

Now \(l>0\), so \(q\) is odd. At least \(10k\) dimensions remain in the factors of degrees one and two, by the respective bounds. Thus one elementary type in the full input occupies at least \(5k\) dimensions. For each loopless orbit choose one such type as a mark. The choice need not be unique. The following rules commute with scaling of a marked input.

### 3.1 A primary two-space as mark

Suppose the mark is a primary two-space \(P\), denoting a similarity class of matrices. The input has at least \(\lceil5k/2\rceil\ge t+2l+\lceil l/2\rceil\) copies. Change \(l\) copies to \(-P\) and leave the remaining multiset unchanged. Indeed, negate those copies and realize the reciprocal part by §1 on \(t\) other copies of \(P\). Necessarily \(P\not\sim -P\), or the input itself has a self-edge. For a known mark reversal is unique.

Suppose another such input with a different mark \(Q\) has the same output after alignment. The output has at least \(l\) copies of \(-Q\) and \(t+l+\lceil l/2\rceil\) copies of \(Q\). On reversing the \(P\)-change, no copies of \(-Q\) are lost because \(P\ne Q\), and at most \(l\) copies of \(Q\) are lost. In the first input use \(t\) copies of \(Q\) for the reciprocal part. There are still \(\lceil l/2\rceil\) pairs \(Q,-Q\). Negating both members swaps the pair and uses two negative factors. If \(l\) is odd, the last pair can realize a single negative factor by §1. Indeed the elementary divisors of \(Q,-Q\) are coprime since \(Q\not\sim -Q\), so their sum is cyclic of degree four. This contradicts looplessness.

The orbit weight cannot decrease. If the input weight exceeds one, every elementary divisor has even exponent, since the marked one has exponent at most two and their gcd with \(q-1\) must exceed one. Thus \(P=J_2(a)\) and all exponents stay even. A scalar stabilizing the output must fix \(P\), by applying the preceding collision argument also to the scalar multiple of the same input. This forces that scalar to be 1. The output weight is therefore two, at least the input weight by [the determinant quotient formula](linear_homology.md#1-two-determinant-slices-and-their-weights).

### 3.2 A singleton as mark

Suppose the mark is \(a\) with at least \(5k\) singletons. Change \(2l\) of these to \(-a\) to supply all negative pairs. When \(t=0\) this is the whole rule. Otherwise also perform one of the following operations. Here \(R_a\) is the multiset of elementary divisors defined in §2, of total dimension \(2t\), containing neither \(a\)- nor \((-a)\)-singletons.

Strip as many full copies of \(R_a\) as possible from the input, say \(i\) copies. Among the remaining singletons of eigenvalue different from \(a,-a\), let \(u\) be the maximum multiplicity of any one such eigenvalue, or zero if none remain.

* If \(u\ge t\), leave the multiset unchanged for the reciprocal part. Pair \(t\) singletons of one such eigenvalue with \(t\) copies of \(a\) to obtain the identical cyclic two-spaces required by §1.
* If \(u<t\) and \(i\ge2\), again leave that part unchanged. One \(R_a\) suffices by the trace-field self-edges of §1.
* If \(u<t\) and \(i=0\), replace \(2t\) additional \(a\)-singletons by one \(R_a\).
* If \(u<t\) and \(i=1\), replace one \(R_a\) by \(2t\) singletons at \(a\). This uses the inverse matrices \(U_j^{-1}\), each similar to \(U_j\).

All operations are disjoint from the negative changes. They leave at least \(5k-2k=3k\) singletons at \(a\) and give orbit weights one. Given the output and \(a\), the value \(u\) can be recomputed unchanged. The maximum number of full \(R_a\)'s is unchanged for \(u\ge t\). For \(u<t\) it has undergone just the transposition of 0 and 1. This recovers the input, including when \(R_a\) has repeated factors. The transposition avoids a potential collision between adding a full copy and keeping one already present.

Now suppose two different singleton marks \(a,b\) have coinciding outputs after alignment. The output has at least \(3k\) singletons at each mark. Reversing the first change loses at most \(2k\) at \(b\), so the first input contains at least \(k\) at \(b\). If \(b=-a\), use \(k\) disjoint pairs \(a,-a\). Use \(l\) for negative pairs by swapping, and use the other \(t\) identical two-spaces for the reciprocal part by §1. This gives a self-edge.

Let \(b\ne\pm a\). The first change must have left the reciprocal part unchanged. Indeed, in a transposition case the output contains at most one full \(R_a\), so stripping copies of it leaves at least \(3k-2t\ge t\) singletons at \(b\), contrary to \(u<t\). Therefore the first input already had all the output singletons at \(b,-b\). There are at least \(3k\) at \(b\) and \(2l\) at \(-b\), the latter from the second mark. Use \(l\) pairs \(b,-b\) for the negative factors and \(t\) pairs \(a,b\) for the remaining factors. This is another self-edge contradiction.

### 3.3 A collision between the two rules

The change at a primary two-space never modifies any singleton. A coinciding output from a singleton mark \(a\) has at least \(3k\) singletons at \(a\) and \(2l\) at \(-a\). The input marked at a two-space already had all of these, so it can realize the negative factors on opposite singleton pairs and the remaining factors on its marked two-spaces. Thus it has a self-edge.

All marked changes are therefore injective on the chosen loopless orbits and meet the weight requirement. The orbit argument proves the claim. See [the local tests](check_semisimple.py) for finite replays of the simultaneous matrix changes and the rules for stripping and restoring marks. [The trace-field tests](check_trace_fields.py) check the higher-degree changes and explicit conjugators after restriction of scalars.
