**Round 3 — major breakthrough, `PARTIAL_PROGRESS`.**

I established the stronger lower bound
\[
\boxed{B_7\ge 7^{19}=11,398,895,185,373,143.}
\]

The construction also gives a four-generator finite 7-group of class 19 and exponent 49 whose Hughes subgroup has index exactly **343**, providing the example requested in [Kourovka 8.85](https://arxiv.org/pdf/1401.0300v52#page=32).

Two independent exact verifiers passed:

- 308,756,448 prefix equations.
- 1,560,935,376 word-and-window cases.

Lean verified six supporting theorems using only standard axioms. The finite certificate and its group construction remain computer-assisted paper proofs.

**Kourovka 17.118 remains open.** The next unresolved degree at 7 is 25. No fundamental barrier was established.

Updated files: [solution.md](./solution.md), [RESULT.json](./RESULT.json), [lower.lean](./lower.lean), and the [complete Round 3 verification package](./round3_replay.zip).

`round: 3` · `hard_barrier: false`