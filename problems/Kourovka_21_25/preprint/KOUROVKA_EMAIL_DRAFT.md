To: khukhro@yahoo.co.uk, mazurov@math.nsc.ru
Subject: Solution to Kourovka Notebook Problem 21.25 (Breuer-Guralnick / Burness)

Dear Professors Khukhro and Mazurov,

Following my earlier message regarding Problem 21.2, I am writing to share a computer-assisted affirmative solution to Problem 21.25 from the 21st edition of the Kourovka Notebook (posed by T. C. Burness following T. Breuer and R. M. Guralnick):

  Problem 21.25: Let G be a finite simple group and let p_1, p_2 be any (not necessarily distinct) prime divisors of |G|. Can we always find Sylow p_i-subgroups H_i such that G = <H_1, H_2>?

Answer: Yes (including the open equal-prime case p_1 = p_2).

Our proof uses the Classification of Finite Simple Groups, probabilistic and maximal-subgroup bounds, two-Levi character inner products, a first-principles bound on rational classes of twisted tensor stabilizers, and exact computational certificates covering 76,969 model-prime-pair instances across 322 group models (including 4,158 diagonal equal-prime cases). Low-dimensional classical maximal subgroup inventories are machine-authenticated against GAP ClassicalMaximals 1.4, and all eight maximal classes of the Tits group against GAP CTblLib 1.3.11. Thirty-two foundational and finite-case auxiliary theorems are additionally kernel-verified in Lean 4.36.0.

The preprint PDF is attached and permanently archived on Zenodo, together with all verification scripts, Lean 4 files, and four rounds of independent adversarial referee reports on GitHub:

- Zenodo Preprint (DOI): https://doi.org/10.5281/zenodo.25687670
- GitHub Release & Verification Suite: https://github.com/3250mingxiang-maker/open-math-solutions/releases/tag/v1.1.0

As disclosed in the preprint, AI assistance (gpt-6.3-astra) was used under my orchestration during proof development, verification, and adversarial auditing, with all computational certificates and Lean 4 declarations deterministically verified. Comments or independent checks by finite group theorists are warmly welcomed.

Best regards,
Bohao Xue
Zhejiang University
3250mingxiang@gmail.com
