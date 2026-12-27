# Email Draft to the Editors of *The Kourovka Notebook*

- **To:** `khukhro@yahoo.co.uk` (E. I. Khukhro), `mazurov@math.nsc.ru` (V. D. Mazurov)
- **Optional Cc:** M. Amiri (proposer of Problem 21.2, if desired)
- **Subject:** Proposed affirmative solution to Kourovka Notebook Problem 21.2
- **Attachment:** `kourovka_21_2_preprint.pdf` (from `E:\AI\open-math-hunter\verified-repo\problems\Kourovka_21_2\preprint\kourovka_21_2_preprint.pdf`)

---

Dear Professors Khukhro and Mazurov,

I am writing to share a proposed computer-assisted affirmative solution to **Problem 21.2** from the 21st edition of *The Kourovka Notebook* (posed by M. Amiri):

> *Let $S$ be a finite simple group, and let $G$ be a finite group for which there exists a bijection $f : G \to S$ such that $|x|$ divides $|f(x)|$ for all $x \in G$. Must $G$ necessarily be simple?*

In the attached preprint (*Simplicity of Finite Groups Admitting an Order-Dividing Bijection onto a Finite Simple Group: A Computer-Assisted Resolution of Kourovka Problem 21.2*), we give a computer-assisted proof that the answer is **yes**.

### Brief Outline of the Proof
1. **Combinatorial & Structural Reductions:** Hall's marriage theorem characterizes the existence of $f$ by $c_G(U) \le c_S(U)$ for every divisibility up-set $U$ of element orders, yielding quotient inequalities $|H|c_{G/H}(U) \le c_S(U)$ and forbidding normal Sylow $p$-subgroups for every $p \mid |S|$. Note that we only assume prime-graph *edge inclusion* (not graph or spectrum equality).
2. **$\mathrm{PSL}_2(q)$ ($q \ge 4$):** Settled by an elementary, classification-free counting proof using the three coprime element-order blocks.
3. **Alternating Groups ($A_n$):** Settled by direct character-table sieve ($n \le 28$), finite non-alternating order enumeration ($29 \le n < 1000$), and a prime-graph independence / Sylvester–Schur / subset-sum argument ($n \ge 1000$).
4. **Sporadic, Exceptional, and Classical Groups (via CFSG):** Handled by exact integer arithmetic sieves with recursive Lucas/Pocklington primality certificates over GAP CTblLib 1.3.11 (through $|S| \le 10^{60}$ for classical types), a large-rank coclique and full-multiplicity reduction ($n \ge 160$, with a self-contained replacement proof avoiding an invalid inference in an earlier literature proof), and two-prime / characteristic-part arguments closing the remaining 86 distinct pairs.

### Verification Scope & Transparency
- **Preprint DOI (Zenodo):** `https://doi.org/10.5281/zenodo.25679447`
- **Reproducible Code & Audits (GitHub Release `v1.0.0`):** `https://github.com/3250mingxiang-maker/open-math-solutions/releases/tag/v1.0.0`
- All finite computations were independently re-implemented from scratch without shared code and verified byte-for-byte against GAP CTblLib 1.3.11 (SHA-256 pinned).
- Nine foundational lemmas (Hall equivalence, quotient counts, prime-power kernel bound, Sylow normality transfer, prime order, all simple targets of order 60, and an isolated-prime non-splitting lemma) are additionally kernel-verified in Lean 4.36.0 with zero `sorry` and only standard axioms; the full classification proof itself is not formalized in Lean 4.
- **AI Assistance Disclosure:** In the interest of full academic transparency, the initial proof, independent verifiers, partial Lean 4 files, and two independent rounds of adversarial auditing were developed with AI assistance (`gpt-6.3-astra`) under my supervision, with all computational claims and Lean 4 declarations deterministically verified.

I would be very grateful for any feedback or independent expert scrutiny, and I hope this may be of interest for the *Archive of Solved Problems* in a future edition of *The Kourovka Notebook* if verified by the community.

With best regards,

**Bohao Xue**
Zhejiang University
Email: `3250mingxiang@gmail.com`
GitHub: `https://github.com/3250mingxiang-maker/open-math-solutions`
