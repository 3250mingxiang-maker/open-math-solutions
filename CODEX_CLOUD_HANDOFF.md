# Codex Cloud Handoff — Kourovka_17_118

- **Problem:** Kourovka Problem 17.118 (E. I. Khukhro: Characteristic Subgroup Index vs Exponent-p Bound)
- **Branch:** `wip/kourovka-17-118-round3-handoff`
- **Target Directory:** `attempts/Kourovka_17_118/`
- **Original Formal Statement:** `attempts/Kourovka_17_118/original.lean`
- **Local Status:** Completed 3 rounds (Round 3 major_breakthrough: sharp p=5 values B_5=5^9, L_5=25, Delta_5=4/125 AND full minimum-class degree-19 solution at p=7 giving B_7>=7^19, Hughes index 343 / Kourovka 8.85!).

## Latest Local RESULT.json
- **Status:** `PARTIAL_PROGRESS`
- **Progress:** `major_breakthrough`
- **Summary:** I solved the full minimum-class degree-19 problem at p=7 with a twice-verified determinant certificate, proving B_7 >= 7^19, c_7(19) = 19 and the independence of K_19 from the earlier laws. The construction gives a four-generator finite group of class 19 and exponent 49 with Hughes index exactly 343, as requested in Kourovka 8.85, and Delta_7 <= 6/2401. Kourovka 17.118 remains open because this gives a single finite lower bound, with neither a bound for every prime nor an unbounded sequence for a fixed prime.
- **Promising Next Angle:** At p=7 the next rank is d=5. Test Q_24(x^6,y^6,z^6,w^6) modulo the six-, twelve- and eighteen-input Lie evaluations. Section 12.7 reduces the last family to 30 shapes in every rank for determinant functionals, and bounds the number of tests for every fixed distance below the target independently of rank. For the six-input rows use the generic bivector [x,y]+[z,w] and the vector x, reducing by their simultaneous stabilizer. The twelve-input family is the next intermediate constraint. An extension by separated shuffle products across a fixed alphabet split is impossible (Section 12.6). If class 25 fails, a higher-class realization needs depth 31,37,... and a 126-dimensional Sym^5((F_7^5)^*) quotient of the additional relations after the removals of Sections 9.3-9.4. At depth 31 and beta=(5,5,5,5,5) only permutations of (11,5,5,5,5) contribute. For the full conjecture one needs a uniform mechanism, not just more individual positive ranks.

## Strict Ground Rules for Codex Cloud
1. **Do NOT touch `problems/` or `README.md` on this branch** — do all work inside `attempts/Kourovka_17_118/`.
2. **Exact statement fidelity:** Never weaken, reinterpret, or use tautological `answer` encodings against `attempts/Kourovka_17_118/original.lean`.
3. **Honest verification:** Any Lean 4 claim must compile with zero `sorry`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), and zero warnings; any numerical/combinatorial check must use exact integer/rational arithmetic or independently replayed witnesses.
4. **Before finishing your session**, commit a clean checkpoint on this branch (`attempts/Kourovka_17_118/RESULT.json`, `solution.md`, all code/Lean files, removing temporary build artifacts / large logs) and print a concise status summary.
