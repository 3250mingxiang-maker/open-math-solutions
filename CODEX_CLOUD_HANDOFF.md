# Codex Cloud 接力作战包（环境配置 + 完整提示词 + 混搭题单）

> 适用场景：23:30 本地断电后，在 **ChatGPT Codex Cloud**（`chatgpt.com/codex`）无缝接力推进公开数学难题攻关与盲审。

---

## 一、Codex Cloud 仓库与环境配置（Environment Setup）

### 1. 建议绑定的 GitHub 仓库
- 推荐直接绑定你的仓库 **`3250mingxiang-maker/open-math-solutions`**（所有成果可直接在云端开 PR 归档到 `attempts/<problem_id>/`，绝不污染 `master` 分支上的已发布目录 `problems/`；等盲审通过后再合入 `problems/` 并打 Release）。
- 如果想要完整 Lean 4 + Mathlib 检查能力，可以在 Setup Script 里自动浅克隆 `google-deepmind/formal-conjectures` 并拉取预编译 Mathlib 缓存（仅需约 1–2 分钟）。

### 2. Codex Cloud `Setup Script`（直接整段复制到 Environment -> Setup script）

```bash
#!/usr/bin/env bash
set -euo pipefail

# 1. Python exact-math, SAT, SMT & graph-theory stack
python3 -m pip install --upgrade pip
pip install sympy numpy scipy networkx z3-solver python-sat requests pyyaml pymupdf

# 2. Optional: GAP (for finite group theory / Kourovka problems)
if command -v apt-get >/dev/null 2>&1; then
  sudo apt-get update -qq || true
  sudo apt-get install -y -qq gap gap-table-of-marks gap-character-tables curl git || true
fi

# 3. Optional: Lean 4.36.0 + google-deepmind/formal-conjectures (enable if you want Lean kernel verification)
if ! command -v elan >/dev/null 2>&1; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0
fi
export PATH="$HOME/.elan/bin:$PATH"

if [ ! -d "/tmp/formal-conjectures" ]; then
  git clone --depth 1 https://github.com/google-deepmind/formal-conjectures.git /tmp/formal-conjectures
  cd /tmp/formal-conjectures
  lake exe cache get || true
  lake build FormalConjecturesUtil || true
fi

# 4. Prevent thread thrashing inside cloud containers
export OMP_NUM_THREADS=2
export OPENBLAS_NUM_THREADS=2
export MKL_NUM_THREADS=2
export NUMEXPR_NUM_THREADS=2
```

> **提示**：Codex Cloud 运行期间默认断网（只有 Setup Script 阶段联网），所以**所有需要用到的第三方包、GAP 数据库和 `formal-conjectures` 源码都必须在上面的 Setup Script 里一次性装好**！

---

## 二、核心提示词模板 1：单题深度攻关（Deep-Drill Hunter Prompt）

把下面整段复制到 Codex Cloud 新任务，只替换顶部 `【题目信息】` 即可：

```markdown
You are a world-class research mathematician, Lean 4 formalizer, and computational algebraist attacking an OPEN mathematical conjecture from `google-deepmind/formal-conjectures`.

### Target Problem
- Problem ID: <PROBLEM_ID>
- Lean File: `/tmp/formal-conjectures/FormalConjectures/<PATH>.lean`
- Statement: <PASTE EXACT STATEMENT OR LEAN FILE CONTENTS HERE>

### Workspace & Discipline
- Put ALL work for this problem inside `attempts/<PROBLEM_ID>/`. Do NOT modify any existing directory under `problems/`.
- Use `OMP_NUM_THREADS=2`, `OPENBLAS_NUM_THREADS=2`, `MKL_NUM_THREADS=2`, and `lake env lean -j2`.

### Strict Anti-Hallucination & Scientific Integrity Rules
1. **ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `native_decide` cheats** if claiming `PROVED_LEAN` or `DISPROVED_LEAN`. Always run `lake env lean` and verify `#print axioms <thm>` prints ONLY standard axioms `[propext, Classical.choice, Quot.sound]`.
2. **Exact Arithmetic Only for Proofs**: Never rely on floating-point approximations to certify an inequality or boundary case. Use Python `fractions.Fraction`, exact integers, SymPy, Z3, PySAT, or GAP exact arithmetic. Every verification script must reject `-O` (`if not __debug__: raise RuntimeError("assertions required")`).
3. **Two-Track Attack**:
   - **Track A (Counterexample Search)**: Systematically search small/structured finite instances (Python, SAT/Z3, GAP, algebraic constructions) to test whether the conjecture is FALSE. A single verified finite counterexample can often be 100% formalized in Lean 4!
   - **Track B (Rigorous Proof)**: Develop a complete mathematical proof (or reduction + classification + computer-assisted proof). Formalize the exact reduction and key supporting lemmas in Lean 4.36.0 (`Reduction.lean` / `Partial.lean`), and clearly separate what is Lean-verified from what is a paper/computer-assisted proof.
4. **Honest Classification**: Never overclaim. Classify your outcome strictly into one of:
   - `PROVED_LEAN` / `DISPROVED_LEAN` (100% end-to-end Lean 4 proof of the exact target statement with zero `sorry` and standard axioms only)
   - `CANDIDATE_PAPER_PROOF` (complete rigorous human/computer-assisted proof with zero open cases and full deterministic replay scripts; requires multi-round blind adversarial refereeing before publication)
   - `PARTIAL_PROGRESS` (genuinely open after exhausting current angles; record exact bounds, verified subcases, Lean lemmas, and the most promising next angle for a follow-up round).

### Required Deliverables inside `attempts/<PROBLEM_ID>/`
1. `solution.md` — clear, self-contained mathematical writeup with explicit statement of scope, external citations, and reproduction commands.
2. Deterministic Python/GAP verification scripts + independent zero-shared-code sanity checker.
3. Lean 4.36.0 file(s) (`Solution.lean` or `Reduction.lean` / `Partial.lean`) compiled cleanly against `/tmp/formal-conjectures` with `#print axioms` log saved to `lean.log`.
4. `RESULT.json` containing:
   ```json
   {
     "problem_id": "<PROBLEM_ID>",
     "status": "PROVED_LEAN | DISPROVED_LEAN | CANDIDATE_PAPER_PROOF | PARTIAL_PROGRESS",
     "direction": "true | false | open",
     "lean_verified": true/false,
     "python_verified": true/false,
     "progress_in_last_round": "breakthrough | steady_progress | stalled",
     "hard_barrier": true/false,
     "summary": "Concise honest summary of what was proved/checked and what remains open",
     "promising_next_angle": "Concrete next mathematical step if PARTIAL_PROGRESS"
   }
   ```
```

---

## 三、核心提示词模板 2：独立盲审对抗裁判（Adversarial Referee Prompt）

> **这是我们把 `21.2`、`21.25`、`21.28` 打磨到发表级的真正核心！**
> 只要某个任务报出 `CANDIDATE_PAPER_PROOF`，**绝不直接发布**——立刻开一个**全新的 Codex Cloud 会话**（不共享上下文），把下面提示词贴进去做 2～3 轮独立盲审，直到 `fatal_flaws: []`、`remaining_gaps: []` 且三大 audit 标志全为 `true`：

```markdown
You are a **fresh, blind, world-class research mathematician and Annals of Mathematics referee**. Your job is to **adversarially try to BREAK** the candidate proof in `attempts/<PROBLEM_ID>/` and accept NOTHING on faith.

### Mandatory Audit Checklist
1. **Statement Fidelity**: Compare the proved statement literally against `/tmp/formal-conjectures/FormalConjectures/<PATH>.lean`. Check edge cases (trivial/small parameters, equal primes, odd/even characteristic, empty/singleton types, non-maximal vs maximal subgroups).
2. **Line-by-Line Proof Audit**: Check EVERY cited theorem's exact hypotheses (do NOT allow citing a theorem outside its characteristic, rank, torus, or simplicity assumptions!). Check every case split for completeness — list any missing family, exceptional isomorphism, small field, or boundary case.
3. **Zero-Shared-Code Independent Replay**:
   - Inspect every Python/GAP script for tautologies, skipped rows, silent rounding, hardcoded passes, or `-O` assertion stripping.
   - Write your OWN standalone `independent_audit.py` importing ZERO submission code to independently recompute the tightest boundary cases and verify all data tables against primary machine-readable sources (e.g., GAP `ClassicalMaximals`, `CTblLib`, arXiv PDF tables).
   - Add **negative mutation tests**: deliberately delete/corrupt a critical row or case in memory and confirm the verifier REJECTS it!
4. **Lean 4.36.0 Kernel Audit**: Run `lake env lean -j2` inside `/tmp/formal-conjectures` on all submitted `.lean` files. Confirm exit 0, zero `sorry`/`admit`, and `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
5. **Fix & Re-Verify OR Reject Honestly**:
   - Put the cleaned, patched version in `attempts/<PROBLEM_ID>_audit/patched/` and re-verify everything from scratch.
   - Write `REFEREE_REPORT.md` and `AUDIT_RESULT.json`:
     ```json
     {
       "problem_id": "<PROBLEM_ID>",
       "verdict": "VERIFIED_PUBLISHABLE | VERIFIED_AFTER_FIXES | GAPS_REMAIN | FATAL_FLAW",
       "fatal_flaws": [],
       "fixed_gaps": [],
       "remaining_gaps": [],
       "citation_audit_passed": true/false,
       "code_audit_passed": true/false,
       "lean_audit_passed": true/false,
       "summary": "2-4 sentence brutally honest verdict"
     }
     ```
```

---

## 四、接力推进建议（断电前 vs 云端）

### 1. 已同步到 `wip/cloud-handoff-20261227` 分支的高价值在研进度（可在 Codex Cloud 直接续跑）

> 在 Codex Cloud 新建任务时选择仓库 **`3250mingxiang-maker/open-math-solutions`**、分支 **`wip/cloud-handoff-20261227`**，然后直接粘贴下面对应题目的**续跑提示词**即可接力！

#### 续跑题 A：`Kourovka_21_26`（Sylow 同步交猜想 — 潜力最高）
- **本地已完成进度**（已同步至 `attempts/Kourovka_21_26/`）：证明了所有可解群的奇素数 Sylow 同步交，以及阶 $< 675{,}000{,}000$ 可解群的完整同步交；构造了辅助线性加强版的 $\mathbb{F}_7^2$ 反例（`obstruction.py`）；`solution.md` 已达 146 KB。
- **Codex Cloud 续跑提示词**：
```text
Continue our work on Kourovka Notebook Problem 21.26 (Sylow synchronization conjecture) inside `attempts/Kourovka_21_26/`.
Read `attempts/Kourovka_21_26/RESULT.json`, `attempts/Kourovka_21_26/solution.md`, `attempts/Kourovka_21_26/obstruction.py`, and `attempts/Kourovka_21_26/psl2_cells.py`.
Follow the exact next angle: analyze the faithful irreducible solvable action in degree 8 over F_5 without an order bound, extend the normal C_3^2 argument to higher-rank 3-cores and noncore 3-minima, and also test almost-simple/non-solvable extensions for a finite counterexample (if a counterexample exists, formalize it completely in Lean 4.36.0!). Follow all strict anti-hallucination, exact-arithmetic, `-O`-guard, and `#print axioms` rules in `CODEX_CLOUD_HANDOFF.md`. Update `attempts/Kourovka_21_26/solution.md`, verification scripts, Lean files, and `RESULT.json`.
```

#### 续跑题 B：`Kourovka_20_12`（Bergman 唯一 $n$ 重乘积性质 — SAT 反例高爆发型）
- **本地已完成进度**（已同步至 `attempts/Kourovka_20_12/`）：Lean 4.36.0 核验了元数下降、左 Følner 群等价性、弱扩散群情形、任意右填充行避开引理及 $(3, m)$（$m \le 3$）三元组；双 SAT 引擎（CaDiCaL + Glucose）排除了总大小 $\le 10$ 及 $(3,3,5)$ 情形。
- **Codex Cloud 续跑提示词**：
```text
Continue our work on Kourovka Notebook Problem 20.12 (Bergman's unique n-fold product property) inside `attempts/Kourovka_20_12/`.
Read `attempts/Kourovka_20_12/RESULT.json`, `attempts/Kourovka_20_12/solution.md`, `attempts/Kourovka_20_12/partial.lean`, and `attempts/Kourovka_20_12/gates.py`.
Follow the exact next angle: push the SAT/combinatorial search on `(4,3,5)` (cases 72 & 85 via spanning-tree contacts and transitive coset actions of index <= 3 nonamenable middle subgroups) to either find an embeddable finite counterexample (and formalize it 100% in Lean 4!) or prove further general obstructions. Follow all strict verification & Lean `#print axioms` rules in `CODEX_CLOUD_HANDOFF.md`.
```

#### 续跑题 C：`Arxiv_2612.03591_OlsonConstants`（2026-12 加性组合：Subocz 与 Erdős Olson 常数猜想）
- **本地已完成进度**（已同步至 `attempts/Arxiv_2612.03591_OlsonConstants/`）：已编写并编译 18 KB `Partial.lean`，并用 CUDA/Python 精确扫完了一大批中小阶非循环阿贝尔群（`noncyclic.jsonl`、`completion.log`、`wide_check.log`）。
- **Codex Cloud 续跑提示词**：
```text
Continue our work on `Arxiv_2612.03591_OlsonConstants` (Han-Liu-Zhong Dec 2026: Erdős sqrt(2|G|) threshold and Subocz's conjecture on Olson constants for general finite abelian group orders) inside `attempts/Arxiv_2612.03591_OlsonConstants/`.
Read `attempts/Arxiv_2612.03591_OlsonConstants/Partial.lean`, `completion.log`, `noncyclic.jsonl`, and the Lean specification `/tmp/formal-conjectures/FormalConjectures/Arxiv/2612.03591/OlsonConstants.lean`.
Search systematically for a small/medium finite counterexample to either Erdős's threshold or Subocz's conjecture (which can be 100% formalized in Lean 4.36.0 for Palomar Registry!), OR combine effective small-order verification with an explicit effective threshold proof. Follow all strict anti-hallucination and Lean `#print axioms` rules in `CODEX_CLOUD_HANDOFF.md`, and write `solution.md` + `RESULT.json`.
```

### 2. 混搭扩面推荐题单（全部已通过 `google-deepmind/formal-conjectures` GitHub PR/Issue 实时查重，无撞车）

| 题号 | 领域 | `formal-conjectures` 路径 | 推荐理由 |
| :--- | :--- | :--- | :--- |
| **`Arxiv_2612.11566_LineAllEvenSets`** | 有限几何 / 组合（2026-12） | `FormalConjectures/Arxiv/2612.11566/` | 全新 2026 年 12 月新题，结构自洽，适合 SAT/线性代数搜索 + 纯 Lean 4 冲 **Palomar Registry** |
| **`Arxiv_2612.03591_OlsonConstants`** | 加性组合 / 有限群零和（2026-12） | `FormalConjectures/Arxiv/2612.03591/` | Subocz 猜想与 Olson 常数，计算搜索 + 归纳证明双通道友好，有纯 Lean 4 机会 |
| **`Arxiv_2610.32192_HexagonalIdentifyingCodes`** | 图论 / 识别码密度（2026-10） | `FormalConjectures/Arxiv/2610.32192/` | 六角网格最小识别码密度，非常适合 discharging / LP / SAT 精确证明 |
| **`Arxiv_2611.30333_BinaryFanoPlane`** | 有限几何 / $q$-模拟（2026-11） | `FormalConjectures/Arxiv/2611.30333/` | 二元 Fano 平面存在性，经典离散搜索 + 编码/设计结构题 |
| **`Kourovka_21_113a`** | 有限群局部表示论（G. Robinson 2026） | `FormalConjectures/Kourovka/21_113a.lean` | 延续你的有限群论强项，特征标与 $p$-局部结构问题 |
| **`Kourovka_21_82`** | 自由群特征商（A. Lubotzky 2026） | `FormalConjectures/Kourovka/21_82.lean` | $F_n$ ($n \ge 3$) 有限单特征商猜想 |

> **云端防撞车提醒**：每次在 Codex Cloud 开新题前，先用本地或网页快速搜一下 `google-deepmind/formal-conjectures` 的 Issues/PRs（比如我们刚才查重时就当场避开了已有反例 PR 的 `2612.09732` 和刚被 Palomar 证伪的 `2610.09474`！）。

