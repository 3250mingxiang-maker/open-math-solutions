/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FormalConjecturesUtil

/-!
# Proper edge colorings with rainbow diamonds

A *diamond* is the graph $K_4$ minus an edge. A *D-coloring* of a graph $G$ is a proper edge
coloring such that every diamond subgraph of $G$ is rainbow, meaning that its five edges get
distinct colors. The *D-chromatic index* $\chi'_D(G)$ is the least number of colors in a D-coloring
of $G$. This is a weakening of the B-coloring of Gyárfás and Sárközy.

In analogy with the Erdős–Nešetřil conjecture on the strong chromatic index, the paper conjectures
that $\chi'_D(G) \le \Delta^2 / 2 + \Delta / 2$ for every graph of maximum degree $\Delta$. The
bound would be sharp, since $K_{\Delta+1}$ needs $\binom{\Delta + 1}{2}$ colors. The paper verifies
the conjecture for $\Delta \le 5$ and proves the general upper bound $9 \Delta^2 / 16 + \Delta / 2$.

*Reference:* [arxiv/2606.06831](https://arxiv.org/abs/2606.06831)
**Proper edge coloring with rainbow diamonds**
-/

@[expose] public section

/-!
## Proof structure

The auxiliary declarations are in `Diamond`. Section numbers refer to `solution.md`.
The last section gives the original definitions and discharges Wang's conjecture.

* `Path.three_steps`, `Cut.no_cross`, `Vol.certificate` prove the numerical
  implications used in §§3–5. All finite tests reduce in the kernel.
* `Host` describes a regular host via its closed neighborhoods. `Host.Core`
  records the lower bounds on closed conflict counts. `Host.Root` also
  specifies a vertex of maximum selected degree.
* `Host.Core.two` and `Host.Core.three` prove the overlap bounds in §§2–3.
  `Host.Root.weight` propagates the layer bound (10) and
  `Host.Root.matching_room` proves the component size bound (§§4–5).
* `Host.Root.exterior` controls each external conflict count (§6).
  `Host.Root.barrier` uses Tutte's theorem to exhibit universal edges if
  many groups are needed. `Host.Dense.cut` and `Host.Dense.total` give
  the resulting cut bound and total count (§7).
* The additional result `Host.Core.matching19` proves the degree-19
  matching property for all selected components (§6).
* `Host.Root.lists` and `Host.Root.one_omission` are the list results (§8).
  `Host.color` inducts on the selection. `complete` embeds the input
  into a finite regular host without increasing the degree bound.
-/

/-! Evaluation of integer bilinear certificates on a real orthant. -/
namespace Diamond

noncomputable section
open Finset
variable {I : Type} [Fintype I]

def lin (x : I → ℝ) (a : I → ℤ) : ℝ := ∑ i, (a i : ℝ) * x i
def quad (x : I → ℝ) (A : I → I → ℤ) : ℝ := ∑ i, ∑ j, (A i j : ℝ) * x i * x j

def prod (a b : I → ℤ) : I → I → ℤ := fun i j => a i * b j

lemma quad_pos {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hp : ∃ i, 0 < x i)
    {A : I → I → ℤ} (ha : ∀ i j, 0 < A i j + A j i) : 0 < quad x A := by
  have h (i j : I) : (0 : ℝ) < A i j + (A j i : ℝ) := by exact_mod_cast ha i j
  have e : quad x A + quad x A =
      ∑ i, ∑ j, ((A i j : ℝ) + A j i) * x i * x j := by
    unfold quad
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  obtain ⟨i, hi⟩ := hp
  have hp' : 0 < quad x A + quad x A := by
    rw [e]
    have hn (j k : I) : 0 ≤ ((A j k : ℝ) + A k j) * x j * x k :=
      mul_nonneg (mul_nonneg (h j k).le (hx j)) (hx k)
    exact sum_pos' (fun j _ => sum_nonneg fun k _ => hn j k)
      ⟨i, mem_univ i, sum_pos' (fun k _ => hn i k)
        ⟨i, mem_univ i, mul_pos (mul_pos (h i i) hi) hi⟩⟩
  linarith

variable (x : I → ℝ) (a b : I → ℤ) (A B : I → I → ℤ) (t : ℤ)

lemma lin_add : lin x (a+b) = lin x a + lin x b := by
  simp [lin, add_mul, sum_add_distrib]

lemma lin_sub : lin x (a-b) = lin x a - lin x b := by
  simp [lin, sub_mul, sum_sub_distrib]

lemma lin_scale : lin x (t • a) = (t : ℝ) * lin x a := by
  simp [lin, mul_sum, mul_assoc]

lemma lin_nonneg (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) : 0 ≤ lin x a :=
  sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast ha i) (hx i)

lemma quad_add : quad x (A+B) = quad x A + quad x B := by
  simp [quad, add_mul, sum_add_distrib]

lemma quad_sub : quad x (A-B) = quad x A - quad x B := by
  simp [quad, sub_mul, sum_sub_distrib]

lemma quad_scale : quad x (t • A) = (t : ℝ) * quad x A := by
  simp [quad, mul_sum, mul_assoc]

lemma quad_prod : quad x (prod a b) = lin x a * lin x b := by
  simp only [quad, prod, lin, Int.cast_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

end
end Diamond

/-!
The length-three certificate of Section 3. Masks range from 1 to 15.
Index 15 represents the homogenizing unit, with no memberships.
The matrix is scaled by 10¹⁰ to keep the decision procedure integral.
-/
namespace Diamond.Path

abbrev I := Fin 16

def u : I → ℤ := fun i => if i.val = 15 then 1 else 0

def mem (s : ℕ) : I → ℤ := fun i => if (i.val + 1) &&& s = s then 1 else 0

def hits (k : ℕ) (i j : I) : ℤ :=
  if 3 ≤ mem (2^k) i + mem (2^(k+1)) i + mem (2^k) j + mem (2^(k+1)) j
  then 1 else 0

def row (a : Array ℤ) : I → ℤ := fun i => a[i.val]?.getD 0

def base : I → ℤ := row #[0, 14268, 36664, 14268, 0, 63148, 51767, 0, 35537, 0, 21347, 36664, 21347, 51767, 24679]
def res : I → ℤ := row #[0, 7626, 0, 7626, 31219, 14241, 21562, 0, 1, 31219, 31995, 0, 31995, 21562, 95944]
def two0 : I → ℤ := row #[0, 0, 0, 12601, 1304, 22434, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def two1 : I → ℤ := row #[0, 12601, 0, 0, 0, 22434, 0, 0, 0, 1304, 0, 0, 0, 0, 0, 0]
def star0 : I → ℤ := row #[1473, -4059, 0, 5427, 13225, 13433, 21315, 7585, 0, 17790, 23072, 2366, 2894, 16798, 15182, 0]
def star1 : I → ℤ := row #[-13728, -1368, -2366, 0, -15614, -13433, -15266, 4670, 0, -15401, -25965, 0, -1, -22847, -15182, 0]
def star2 : I → ℤ := row #[4670, 0, 0, -1368, -15401, -13433, -22847, -13728, 0, -15614, -1, -2366, -25965, -15266, -15182, 0]
def star3 : I → ℤ := row #[7585, 5427, 2366, -4059, 17790, 13433, 16798, 1473, 0, 13225, 2894, 0, 23072, 21315, 15182, 0]
def sq0 : I → ℤ := row #[14629, 78, -15202, -78, -6218, 0, 20085, -14629, 0, 6218, -6099, 15202, 6099, -20085, 0, 0]
def sq1 : I → ℤ := row #[8432, 197, -23574, 197, -16807, 8309, 11383, 8432, -14142, -16807, -16913, -23574, -16913, 11383, 37648, -8807]
def sq2 : I → ℤ := row #[-9569, -16019, 2336, 16019, 10665, 0, 26539, 9569, 0, -10665, 47543, -2336, -47543, -26539, 0, 0]
def sq3 : I → ℤ := row #[-5466, -2387, 7953, -2387, -12860, -40582, -12588, -5466, 17311, -12860, 39088, 7953, 39088, -12588, 60501, 5798]
def sq4 : I → ℤ := row #[-8147, -1024, -6562, -1024, -7214, 11866, 602, -8147, -6758, -7214, -10377, -6562, -10377, 602, 7143, 141011]

def score (i j : I) : ℤ :=
  36664 * hits 0 i j + 26672 * hits 1 i j + 36664 * hits 2 i j

def rem (i j : I) : ℤ :=
  max 0 (2 * score i j - (base i + res i + base j + res j))

def diag (i : I) : ℤ := rem i i

def M4 := mem 1 + mem 2 + mem 4 + mem 8
def d4 := M4 - (4 : ℤ) • u

def mat : I → I → ℤ :=
  (625000000 : ℤ) • prod M4 d4 + (20000000000 : ℤ) • prod u u -
  (25000 : ℤ) • prod base d4 -
  (6250 : ℤ) • prod res ((4 : ℤ) • d4 + M4 - (16 : ℤ) • mem 9) -
  (50000 : ℤ) • (rem - prod diag u) -
  (50 : ℤ) • prod two0 ((2000 : ℤ) • mem 5 - (161 : ℤ) • M4) -
  (50 : ℤ) • prod two1 ((2000 : ℤ) • mem 10 - (161 : ℤ) • M4) -
  (25000 : ℤ) • prod star0 ((4 : ℤ) • mem 1 - M4) -
  (25000 : ℤ) • prod star1 ((4 : ℤ) • mem 2 - M4) -
  (25000 : ℤ) • prod star2 ((4 : ℤ) • mem 4 - M4) -
  (25000 : ℤ) • prod star3 ((4 : ℤ) • mem 8 - M4) -
  prod sq0 sq0 - prod sq1 sq1 - prod sq2 sq2 - prod sq3 sq3 - prod sq4 sq4

set_option maxHeartbeats 4000000 in
theorem positive : ∀ i j, 0 < mat i j + mat j i := by decide +kernel

theorem prices : (∀ i, 0 ≤ base i) ∧ (∀ i, 0 ≤ res i) ∧
    (∀ i, 0 ≤ two0 i) ∧ (∀ i, 0 ≤ two1 i) := by decide +kernel

end Diamond.Path

/-! Overlap from an oriented edge table on the four membership bits. -/
namespace Diamond.Path

noncomputable section
open Finset

set_option maxHeartbeats 800000 in
/-- The strictly positive remainder gives the strict reverse of (8). -/
theorem gap (n : I → ℝ) (M d : ℝ)
    (hn : ∀ i, 0 ≤ n i) (hu : n 15 = 1) (hd : d = M - 1)
    (h₀ : lin n (mem 1) = M) (h₁ : lin n (mem 2) = M)
    (h₂ : lin n (mem 4) = M) (h₃ : lin n (mem 8) = M)
    (h₄ : 161/500 * M ≤ lin n (mem 5)) (h₅ : 161/500 * M ≤ lin n (mem 10)) :
    200000 * (M*d + 2) >
      2 * (d * lin n base + (d + M/4 - lin n (mem 9)) * lin n res) +
      quad n rem - lin n diag := by
  have hunit : lin n u = 1 := by
    have ue : u = fun i => if i = 15 then 1 else 0 := by funext i; revert i; decide +kernel
    simp [lin, ue, hu]
  have hm : lin n M4 = 4*M := by rw [M4, lin_add, lin_add, lin_add, h₀, h₁, h₂, h₃]; ring
  have he : lin n d4 = 4*d := by rw [d4, lin_sub, lin_scale, hunit, hm, hd]; norm_num; ring
  have hh := quad_pos hn ⟨15, by rw [hu]; norm_num⟩ positive
  simp only [mat, quad_sub, quad_add, quad_scale, quad_prod, lin_sub, lin_add, lin_scale,
    hunit, hm, he, h₀, h₁, h₂, h₃, Int.cast_ofNat] at hh
  have hp := prices
  linarith only [hh, mul_nonneg (lin_nonneg n two0 hp.2.2.1 hn) (sub_nonneg.mpr h₄),
    mul_nonneg (lin_nonneg n two1 hp.2.2.2 hn) (sub_nonneg.mpr h₅),
    sq_nonneg (lin n sq0), sq_nonneg (lin n sq1), sq_nonneg (lin n sq2),
    sq_nonneg (lin n sq3), sq_nonneg (lin n sq4)]

def pair (A : I → I → ℝ) (v : I → I → ℤ) : ℝ := ∑ i, ∑ j, (v i j : ℝ) * A i j

lemma weighted (A : I → I → ℝ) :
    pair A score = 36664 * pair A (hits 0) + 26672 * pair A (hits 1) +
      36664 * pair A (hits 2) := by
  simp [pair, score, add_mul, mul_assoc, mul_sum, sum_add_distrib]

lemma charge (A : I → I → ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) :
    2 * pair A score ≤ 2 * (∑ i, ((base i : ℝ) + res i) * ∑ j, A i j) + pair A rem := by
  let price (i : I) : ℝ := (base i : ℝ) + res i
  have e : (∑ i, price i * ∑ j, A i j) = ∑ i, ∑ j, price j * A i j := by
    rw [sum_comm (f := fun i j => price j * A i j)]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [hs i j]
  change _ ≤ 2 * (∑ i, price i * ∑ j, A i j) + _
  rw [two_mul (∑ i, price i * ∑ j, A i j)]
  conv_rhs => lhs; rhs; rw [e]
  simp only [pair, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hi : 2 * (score i j : ℝ) - (base i + (res i : ℝ) + base j + res j) ≤ rem i j := by
    exact_mod_cast le_max_right (0 : ℤ) (2 * score i j - (base i + res i + base j + res j))
  dsimp [price]
  linarith only [mul_le_mul_of_nonneg_right hi (ha i j)]

lemma pairs_bound (A : I → I → ℝ) (n : I → ℝ)
    (hc : ∀ i j, A i j ≤ n i * (n j - if i = j then 1 else 0)) :
    pair A rem ≤ quad n rem - lin n diag := by
  have e : (∑ i, ∑ j, (rem i j : ℝ) * n i * (if i = j then 1 else 0)) = lin n diag := by
    simp [lin, diag]
  rw [← e, quad, ← sum_sub_distrib]
  unfold pair
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have hr : (0 : ℝ) ≤ rem i j := by exact_mod_cast le_max_left (0 : ℤ) _
  linarith only [mul_le_mul_of_nonneg_left (hc i j) hr]

/-- The hypotheses are exactly the row, pair and overlap bounds used in Section 3. -/
theorem three_steps (n : I → ℝ) (A : I → I → ℝ) (M d μ : ℝ)
    (hn : ∀ i, 0 ≤ n i) (hu : n 15 = 1) (hd : d = M - 1)
    (h₀ : lin n (mem 1) = M) (h₁ : lin n (mem 2) = M)
    (h₂ : lin n (mem 4) = M) (h₃ : lin n (mem 8) = M)
    (h₄ : 161/500 * M ≤ lin n (mem 5)) (h₅ : 161/500 * M ≤ lin n (mem 10))
    (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hc : ∀ i j, A i j ≤ n i * (n j - if i = j then 1 else 0))
    (hr : ∀ i, ∑ j, A i j ≤ (d-μ) * n i)
    (hμ : 0 ≤ μ) (hh₀ : M*d+2 ≤ pair A (hits 0))
    (hh₁ : M*d+2 ≤ pair A (hits 1)) (hh₂ : M*d+2 ≤ pair A (hits 2)) :
    M/4 + μ < lin n (mem 9) := by
  by_contra! bad
  have rows : (∑ i, ((base i : ℝ) + res i) * ∑ j, A i j) ≤
      d * lin n base + (d + M/4 - lin n (mem 9)) * lin n res := by
    simp only [lin, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have r := hr i
    have h : (∑ j, A i j) ≤ d * n i := by
      linarith only [r, mul_nonneg hμ (hn i)]
    have h' : (∑ j, A i j) ≤ (d + M/4 - lin n (mem 9)) * n i := by
      linarith only [r, mul_le_mul_of_nonneg_right bad (hn i)]
    have hb : (0 : ℝ) ≤ base i := by exact_mod_cast prices.1 i
    have he : (0 : ℝ) ≤ res i := by exact_mod_cast prices.2.1 i
    rw [← mul_sum]
    unfold lin at h'
    linarith only [mul_le_mul_of_nonneg_left h hb, mul_le_mul_of_nonneg_left h' he]
  linarith only [rows, charge A ha hs, pairs_bound A n hc, weighted A, hh₀, hh₁, hh₂,
    gap n M d hn hu hd h₀ h₁ h₂ h₃ h₄ h₅]

end
end Diamond.Path

/-! The layer certificate of Section 4. There are four counts for each
of the common set and the two private sides. All calculations for the
coefficient test use integers, scaling the matrix by 10¹⁰. -/
namespace Diamond.Cut

abbrev I := Fin 12
def coord (k : I) : I → ℤ := fun i => if i = k then 1 else 0
def row (a : Array ℤ) : I → ℤ := fun i => a[i.val]?.getD 0

def balance : I → ℤ := row #[-14425, -19944, 1050, 26673, -60086, -43708, -31312, 12673, 4, 17817, 14349, -18923]
def crossL : I → ℤ := row #[0, 0, 0, 0, 0, 0, 78894, 1, 0, 1, 0, 0]
def crossD : I → ℤ := row #[0, 8260, 0, 0, 43882, 0, 0, 0, 79579, 26853, 1903, 0]
def sq0 : I → ℤ := row #[36892, -8018, -18651, 15335, -6331, 16290, -19777, 6071, -12189, 5185, 13042, 11012]
def sq1 : I → ℤ := row #[-31881, 17403, -25934, 13446, -7079, 37411, -3867, -16129, 835, 40411, -15754, -84]
def sq2 : I → ℤ := row #[12535, -31172, 16710, 48051, 49011, 17616, -10125, -29237, 39326, -8978, -14817, -37948]
def sq3 : I → ℤ := row #[-6893, -67258, -36880, -55559, 31538, 34501, 47557, 34198, 51670, 26752, 45300, 13622]

def w := coord 0 + coord 1 + coord 2 + coord 3
def p := coord 4 + coord 5 + coord 6 + coord 7
def q := coord 8 + coord 9 + coord 10 + coord 11
def a := coord 4 + coord 8
def b := coord 5 + coord 9
def j := coord 6 + coord 10
def k := coord 7 + coord 11
def t2 := p + q
def M2 := (2 : ℤ) • w + t2
def ws := (2 : ℤ) • (coord 0 + coord 1) + coord 2
def ps := (2 : ℤ) • (coord 4 + coord 5) + coord 6
def qs := (2 : ℤ) • (coord 8 + coord 9) + coord 10
def L10 := (5 : ℤ) • (ws + ps) - (3 : ℤ) • M2
def D10 := (3 : ℤ) • M2 - (5 : ℤ) • (ws + qs)

def mat : I → I → ℤ :=
  (10000000000 : ℤ) • prod (coord 0) (j + k) +
  (25000000 : ℤ) • prod (coord 1) ((59 : ℤ) • M2 - (400 : ℤ) • (coord 0 + a - k)) +
  (1250000000 : ℤ) • prod (coord 2) (M2 + (8 : ℤ) • a) +
  (5000000000 : ℤ) • prod (coord 3)
    ((2 : ℤ) • (coord 0 + coord 1 + (2 : ℤ) • (a+b)) - t2) -
  (312500000 : ℤ) • prod t2 ((8 : ℤ) • M2 - (15 : ℤ) • t2) -
  (1000 : ℤ) • prod L10 ((10 : ℤ) • crossL + (80740 : ℤ) • D10) -
  (1000 : ℤ) • prod D10 ((10 : ℤ) • crossD + (80740 : ℤ) • L10) -
  (100000 : ℤ) • prod balance (p - q) -
  prod sq0 sq0 - prod sq1 sq1 - prod sq2 sq2 - prod sq3 sq3

set_option maxHeartbeats 4000000 in
theorem positive : ∀ i j, 0 < mat i j + mat j i := by decide +kernel

theorem prices : (∀ i, 0 ≤ crossL i) ∧ (∀ i, 0 ≤ crossD i) := by decide +kernel

end Diamond.Cut

/-! No selected edge with the layer loss in (11) can straddle the threshold. -/
namespace Diamond.Cut

noncomputable section
open Finset

lemma icoord (x : I → ℝ) (i : I) : lin x (coord i) = x i := by
  simp [lin, coord]

def loss (M t s v c r a b j k : ℝ) : ℝ :=
  s*(j+k) + v*(59/200*M-s-a+k) + c*(M/4+a) + r*(s+v+2*(a+b)-t)

set_option maxHeartbeats 800000 in
theorem no_cross (x : I → ℝ) (M t : ℝ) (hM : 0 < M)
    (hx : ∀ i, 0 ≤ x i)
    (hw : x 0 + x 1 + x 2 + x 3 = M - t)
    (hp : x 4 + x 5 + x 6 + x 7 = t)
    (hq : x 8 + x 9 + x 10 + x 11 = t)
    (hL : 3*M/5 ≤ x 0 + x 1 + x 2/2 + (x 4 + x 5 + x 6/2))
    (hD : x 0 + x 1 + x 2/2 + (x 8 + x 9 + x 10/2) ≤ 3*M/5) :
    t*(M-15*t/8) < loss M t (x 0) (x 1) (x 2) (x 3)
      (x 4 + x 8) (x 5 + x 9) (x 6 + x 10) (x 7 + x 11) := by
  have hn : ∃ i, 0 < x i := by
    by_contra! hz
    linarith only [hw, hp, hM, hz 0, hz 1, hz 2, hz 3, hz 4, hz 5, hz 6, hz 7]
  have ht : lin x t2 = 2*t := by
    simp only [t2, p, q, lin_add, icoord, hp, hq]
    ring
  have hm : lin x M2 = 2*M := by
    simp only [M2, lin_add, lin_scale, ht, w, icoord, hw, Int.cast_ofNat]
    ring
  have hl : 0 ≤ lin x L10 := by
    simp only [L10, ws, ps, lin_add, lin_scale, lin_sub, icoord, hm, Int.cast_ofNat]
    linarith only [hL]
  have hd : 0 ≤ lin x D10 := by
    simp only [D10, ws, qs, lin_add, lin_scale, lin_sub, icoord, hm, Int.cast_ofNat]
    linarith only [hD]
  have hh := quad_pos hx hn positive
  simp only [mat, quad_sub, quad_add, quad_scale, quad_prod, lin_sub, lin_add, lin_scale,
    a, b, j, k, p, q, icoord, ht, hm, hp, hq, Int.cast_ofNat] at hh
  unfold loss
  linarith only [hh,
    mul_nonneg hl (lin_nonneg x crossL prices.1 hx),
    mul_nonneg hd (lin_nonneg x crossD prices.2 hx), mul_nonneg hl hd,
    sq_nonneg (lin x sq0), sq_nonneg (lin x sq1), sq_nonneg (lin x sq2),
    sq_nonneg (lin x sq3)]

end
end Diamond.Cut

/-! Certificate format for Section 5. The formulas work over both ℚ and ℝ. -/
namespace Diamond.Vol

structure Coeff (F : Type) where
  a : F
  b : F
  c : F

section
variable {F : Type} [Field F]

/-- Coefficients after substituting b = l*r + h*s and 1 = r + s. -/
def expand (l h A B C : F) : Coeff F :=
  ⟨A + B*l + C*l^2, 2*A + B*(l+h) + 2*C*l*h, A + B*h + C*h^2⟩

def mix (k : F) (x y : Coeff F) : Coeff F :=
  ⟨k*x.a + y.a, k*x.b + y.b, k*x.c + y.c⟩

variable [LinearOrder F]

def Signs (u w z p : Coeff F) : Prop :=
  0 ≤ u.a ∧ 0 ≤ u.b ∧ 0 ≤ u.c ∧
  z.a*p.a ≤ u.a*w.a ∧
  z.a*p.b+z.b*p.a ≤ u.a*w.b+u.b*w.a ∧
  z.a*p.c+z.b*p.b+z.c*p.a ≤ u.a*w.c+u.b*w.b+u.c*w.a ∧
  z.b*p.c+z.c*p.b ≤ u.b*w.c+u.c*w.b ∧
  z.c*p.c ≤ u.c*w.c

def Test (l L e E t H lo : F) : Prop :=
  let hi := 1 / (H-t)
  let u := expand lo hi (-(1/t)) (H/t-L) (-1)
  let w := mix (7/8) u (expand lo hi 0 (-(E+1/4)) 2)
  let z := expand lo hi (1/8-2*e^2-l/2) (1+E) (-1)
  let p := expand lo hi 0 0 1
  0 ≤ l ∧ L < 1 ∧ 0 ≤ e ∧ 0 < t ∧ t + 1 ≤ H ∧ 17/4 + t*(67/125) ≤ H ∧
  (H-t*(1-L)/2)^2 < 4*t*((19/20+e-l/16)/(1-l)+t*(l*(l+e)/2+e^2)) ∧
  0 < lo ∧ E+1/4 ≤ 2*lo ∧
  (lo+L ≤ 161/500*(1+e) ∨ (lo+L)^2 ≤ 4*(l*(1+e) + 2*e^2)) ∧
  (hi ≤ lo ∨ Signs u w z p)

end

instance (l L e E t H lo : ℚ) : Decidable (Test l L e E t H lo) := by
  unfold Test Signs
  dsimp only
  infer_instance

theorem cast_test {l L e E t H lo : ℚ} (h : Test l L e E t H lo) :
    Test (l : ℝ) L e E t H lo := by
  unfold Test Signs mix expand at *
  dsimp only at *
  simp only [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)] at h
  simp only [sq] at *
  push_cast at h
  exact h

inductive Tree where
  | box (H lo : ℚ)
  | hor (a b : Tree)
  | ver (a b : Tree)

def Tree.check (l L e E t : ℚ) : Tree → Bool
  | .box H lo => decide (Test l L e E t H lo)
  | .hor a b => a.check l ((l+L)/2) e E t && b.check ((l+L)/2) L e E t
  | .ver a b => a.check l L e ((e+E)/2) t && b.check l L ((e+E)/2) E t

end Diamond.Vol

/-! Closed rectangle subdivision witnesses. Each leaf gives H and b₀.
Both children contain the bisecting line. All checks reduce in the kernel. -/
namespace Diamond.Vol

def left : Tree :=
  .ver
    (.hor
      (.ver
        (.hor
          (.ver
            (.hor
              (.box (9912057/1000000) (317/1000))
              (.box (9904449/1000000) (39/125)))
            (.hor
              (.box (2507289/250000) (5233/16000))
              (.box (10023673/1000000) (5153/16000))))
          (.ver
            (.hor
              (.ver
                (.box (395903/40000) (307/1000))
                (.box (9952443/1000000) (1997/6400)))
              (.ver
                (.hor
                  (.box (1237757/125000) (609/2000))
                  (.box (9899257/1000000) (151/500)))
                (.hor
                  (.box (9957993/1000000) (1981/6400))
                  (.box (2488931/250000) (393/1280)))))
            (.hor
              (.ver
                (.box (10018903/1000000) (5073/16000))
                (.box (2019313/200000) (10307/32000)))
              (.ver
                (.box (5007421/500000) (4993/16000))
                (.box (10093461/1000000) (10147/32000))))))
        (.hor
          (.ver
            (.box (317819/31250) (2657/8000))
            (.box (5187073/500000) (219/640)))
          (.ver
            (.hor
              (.box (10184993/1000000) (2617/8000))
              (.ver
                (.box (5091393/500000) (2577/8000))
                (.box (10282349/1000000) (10469/32000))))
            (.box (10371/1000) (1063/3200)))))
      (.ver
        (.hor
          (.ver
            (.hor
              (.ver
                (.hor
                  (.ver
                    (.box (9896639/1000000) (599/2000))
                    (.box (4961839/500000) (19329/64000)))
                  (.ver
                    (.hor
                      (.box (19799029/2000000) (1193/4000))
                      (.box (2474591/250000) (297/1000)))
                    (.hor
                      (.box (19853639/2000000) (19249/64000))
                      (.box (9925801/1000000) (19169/64000)))))
                (.hor
                  (.ver
                    (.box (4976817/500000) (1949/6400))
                    (.box (9986461/1000000) (19651/64000)))
                  (.ver
                    (.hor
                      (.box (19914069/2000000) (1941/6400))
                      (.box (1991229/200000) (1933/6400)))
                    (.box (9984801/1000000) (19491/64000)))))
              (.ver
                (.hor
                  (.ver
                    (.hor
                      (.ver
                        (.box (3958903/400000) (1183/4000))
                        (.box (3964271/400000) (38017/128000)))
                      (.ver
                        (.box (9896197/1000000) (37067/125000))
                        (.box (9909683/1000000) (74339/250000))))
                    (.hor
                      (.ver
                        (.box (3969931/400000) (19089/64000))
                        (.box (19879407/2000000) (38339/128000)))
                      (.ver
                        (.box (4961949/500000) (74637/250000))
                        (.box (9938839/1000000) (30011/100000)))))
                  (.ver
                    (.hor
                      (.box (19790361/2000000) (4733/15625))
                      (.box (989421/100000) (77279/250000)))
                    (.hor
                      (.box (19846027/2000000) (38117/125000))
                      (.box (4961087/500000) (155577/500000)))))
                (.hor
                  (.ver
                    (.hor
                      (.ver
                        (.box (19910599/2000000) (77/256))
                        (.box (19943221/2000000) (38661/128000)))
                      (.ver
                        (.box (9954499/1000000) (151017/500000))
                        (.box (1246359/125000) (76079/250000))))
                    (.hor
                      (.box (19977259/2000000) (19411/64000))
                      (.box (9987953/1000000) (76737/250000))))
                  (.ver
                    (.box (994843/100000) (19197/62500))
                    (.box (1247751/125000) (78003/250000))))))
            (.hor
              (.ver
                (.hor
                  (.ver
                    (.box (10022111/1000000) (4953/16000))
                    (.box (10060533/1000000) (19973/64000)))
                  (.ver
                    (.box (2004139/200000) (4913/16000))
                    (.box (2011871/200000) (19813/64000))))
                (.hor
                  (.box (10101673/1000000) (10067/32000))
                  (.box (404029/40000) (9987/32000))))
              (.ver
                (.hor
                  (.ver
                    (.hor
                      (.box (20049533/2000000) (153411/500000))
                      (.box (2506053/250000) (39153/125000)))
                    (.box (10058349/1000000) (78313/250000)))
                  (.box (10018387/1000000) (4972/15625)))
                (.box (10089323/1000000) (19979/62500)))))
          (.ver
            (.hor
              (.ver
                (.hor
                  (.box (9887971/1000000) (31391/100000))
                  (.box (9886251/1000000) (162777/500000)))
                (.hor
                  (.box (9947049/1000000) (9981/31250))
                  (.box (9945843/1000000) (165519/500000))))
              (.ver
                (.box (1974817/200000) (83541/250000))
                (.box (9934189/1000000) (169829/500000))))
            (.hor
              (.ver
                (.box (10006869/1000000) (163857/500000))
                (.box (252207/25000) (17171/50000)))
              (.ver
                (.box (12507/1250) (10941/31250))
                (.box (2521979/250000) (182571/500000))))))
        (.hor
          (.ver
            (.hor
              (.ver
                (.box (10181257/1000000) (2537/8000))
                (.box (2056329/200000) (5352/15625)))
              (.box (10180403/1000000) (42601/125000)))
            (.box (1037047/100000) (45907/125000)))
          (.ver
            (.box (10158967/1000000) (179217/500000))
            (.box (259313/25000) (102239/250000))))))
    (.hor
      (.ver
        (.box (2114649/200000) (1369/4000))
        (.box (5576607/500000) (51033/100000)))
      (.ver
        (.box (165237/15625) (1324/3125))
        (.box (2790959/250000) (35837/62500))))

set_option maxHeartbeats 16000000 in
theorem left_checked :
    left.check (0) (1/25) 0 (1/4) (17/2) = true := by decide +kernel

def right : Tree :=
  .hor
    (.hor
      (.ver
        (.hor
          (.ver
            (.hor
              (.ver
                (.hor
                  (.ver
                    (.box (309857/40000) (2847/8000))
                    (.box (1948609/250000) (361403/1000000)))
                  (.box (7746407/1000000) (92967/250000)))
                (.hor
                  (.box (3924523/500000) (371581/1000000))
                  (.box (3925021/500000) (193721/500000))))
              (.ver
                (.box (3867159/500000) (11963/31250))
                (.box (7838957/1000000) (3983/10000))))
            (.hor
              (.ver
                (.box (3982409/500000) (200179/500000))
                (.box (507289/62500) (1397/3125)))
              (.box (1593779/200000) (214809/500000))))
          (.ver
            (.hor
              (.ver
                (.box (1547159/200000) (102661/250000))
                (.box (490151/62500) (10651/25000)))
              (.ver
                (.box (773847/100000) (5449/12500))
                (.box (3923519/500000) (225657/500000))))
            (.hor
              (.box (7974107/1000000) (228093/500000))
              (.box (1596089/200000) (240283/500000)))))
        (.box (4107929/500000) (119817/250000)))
      (.ver
        (.hor
          (.ver
            (.hor
              (.ver
                (.box (7742333/1000000) (5739/12500))
                (.box (7852813/1000000) (47457/100000)))
              (.box (1936843/250000) (240293/500000)))
            (.box (1990787/250000) (3093/6250)))
          (.ver
            (.hor
              (.box (7753577/1000000) (25029/50000))
              (.ver
                (.box (7760937/1000000) (259649/500000))
                (.box (7876941/1000000) (133779/250000))))
            (.box (1596271/200000) (26779/50000))))
        (.box (8250147/1000000) (8866/15625))))
    (.hor
      (.ver
        (.hor
          (.ver
            (.hor
              (.ver
                (.box (7769439/1000000) (268451/500000))
                (.box (1577443/200000) (6911/12500)))
              (.ver
                (.box (3889537/500000) (138379/250000))
                (.box (1579717/200000) (8901/15625))))
            (.box (800389/100000) (285791/500000)))
          (.ver
            (.hor
              (.box (7789829/1000000) (2277/4000))
              (.box (1950423/250000) (292093/500000)))
            (.box (2007667/250000) (301941/500000))))
        (.box (8300883/1000000) (318443/500000)))
      (.ver
        (.hor
          (.box (7789903/1000000) (295077/500000))
          (.box (7819071/1000000) (154167/250000)))
        (.box (8367459/1000000) (347157/500000))))

set_option maxHeartbeats 16000000 in
theorem right_checked :
    right.check (1/25) (43/250) 0 (1/4) (6) = true := by decide +kernel

end Diamond.Vol

/-! From the closed box certificates to the real inequalities (16). -/
namespace Diamond.Vol
noncomputable section

def value (x : Coeff ℝ) (r s : ℝ) : ℝ := x.a*r^2 + x.b*r*s + x.c*s^2

lemma eval_expand (r s lo hi b A B C : ℝ)
    (hs : r+s=1) (hb : lo*r+hi*s=b) :
    value (expand lo hi A B C) r s = A+B*b+C*b^2 := by
  calc
    _ = A*(r+s)^2 + B*(r+s)*(lo*r+hi*s) + C*(lo*r+hi*s)^2 := by
      simp only [value, expand]
      ring
    _ = _ := by rw [hs, hb]; ring

lemma eval_mix (r s k : ℝ) (x y : Coeff ℝ) :
    value (mix k x y) r s = k*value x r s + value y r s := by
  simp only [mix, value]
  ring

lemma eval_signs (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) {u w z p : Coeff ℝ}
    (h : Signs u w z p) :
    0 ≤ value u r s ∧ value z r s * value p r s ≤ value u r s * value w r s := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  unfold value
  constructor
  · positivity
  · linarith only [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ r^4),
      mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ r^3*s),
      mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ r^2*s^2),
      mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ r*s^3),
      mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ s^4)]

/-- The common requirements (15) for a boundary vertex of the second layer. -/
structure Local (a z b m : ℝ) : Prop where
  hb : 0 < b
  hm : 0 ≤ m
  h1 : 161/500*(1+z) ≤ b+a
  h2 : 4*(a*(1+z)+2*z^2) ≤ (b+a)^2
  h3 : (2*b-z-1/4)*m+7*m^2/8 ≤ 1/8-2*z^2-a/2+b*(1+z-b)

structure Good (a z t H : ℝ) : Prop where
  ht : 0 < t
  hother : 17/4+t*(67/125) ≤ H
  hcost : ∀ b m, Local a z b m → 1/b + t*min 1 (b+a+m) ≤ H
  hsize : a/16+(1-a)*((H-t*(1-a)/2)^2/(4*t)-t*(a*(a+z)/2+z^2)) < 19/20+z

lemma interp {lo hi b : ℝ} (hl : lo ≤ b) (hh : b < hi) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = 1 ∧ lo*r+hi*s=b := by
  have h : 0 < hi-lo := by linarith
  refine ⟨(hi-b)/(hi-lo), (b-lo)/(hi-lo), div_nonneg (by linarith) h.le,
    div_nonneg (by linarith) h.le, ?_, ?_⟩ <;> field_simp <;> ring

lemma cap {U b m E : ℝ} (hU : 0 ≤ U) (hb : 0 < b)
    (he : E+1/4 ≤ 2*b)
    (hw : b^2*((2*b-E-1/4)*m+7*m^2/8) ≤ U*(7/8*U+2*b^2-(E+1/4)*b)) :
    b*m ≤ U := by
  by_contra! bad
  have hs : U^2 < (b*m)^2 := by nlinarith
  have hn : 0 ≤ 2*b^2-(E+1/4)*b := by
    linarith only [mul_le_mul_of_nonneg_right he hb.le]
  linarith only [hw, hs, mul_le_mul_of_nonneg_right bad.le hn]

lemma gain {l L e E t H lo a z b m : ℝ}
    (hl : l ≤ a) (hL : a ≤ L) (he : e ≤ z) (hE : z ≤ E)
    (test : Test l L e E t H lo) (localb : Local a z b m) :
    1/b + t*min 1 (b+a+m) ≤ H := by
  obtain ⟨hb, hm, h1, h2, h3⟩ := localb
  obtain ⟨hl₀, _, he₀, ht, hHt, _, _, hlo, hElo, hlow, hsign⟩ := test
  have hblo : lo ≤ b := by
    rcases hlow with h|h
    · linarith
    · have hle : l*(1+e) + 2*e^2 ≤ a*(1+z)+2*z^2 := by gcongr; linarith
      have hs : (lo+L)^2 ≤ (b+a)^2 := by linarith
      by_contra! hh
      nlinarith [mul_pos (show 0 < lo+L-(b+a) by linarith) (show 0 < lo+L+(b+a) by linarith)]
  by_cases hh : 1/(H-t) ≤ b
  · have hh' : 1/b ≤ H-t := by
      rw [div_le_iff₀ (by linarith : 0 < H-t)] at hh
      rw [div_le_iff₀ hb]
      linarith
    linarith only [hh', mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (b+a+m)) ht.le]
  push Not at hh
  obtain ⟨r,s,hr,hs,h1s,hval⟩ := interp hblo hh
  have hv := eval_signs r s hr hs (hsign.resolve_left (by linarith))
  simp only [eval_mix, eval_expand r s lo _ b _ _ _ h1s hval] at hv
  let U := -(1/t)+(H/t-L)*b+(-1)*b^2
  have hU : 0 ≤ U := hv.1
  have hw : (1/8-2*e^2-l/2+(1+E)*b-b^2)*b^2 ≤ U*(7/8*U+2*b^2-(E+1/4)*b) := by
    dsimp [U]
    linarith only [hv.2]
  have hcut : (2*b-E-1/4)*m+7*m^2/8 ≤ 1/8-2*e^2-l/2+(1+E)*b-b^2 := by
    linarith only [h3, mul_le_mul_of_nonneg_right hE hm, mul_le_mul_of_nonneg_right hE hb.le,
      hl, pow_le_pow_left₀ he₀ he 2]
  have hbm : b*m ≤ U :=
    cap hU hb (show E+1/4 ≤ 2*b by linarith)
      ((mul_le_mul_of_nonneg_left hcut (sq_nonneg b)).trans (by rwa [mul_comm (b^2)]))
  have hfinal : 1/b + t*(b+L+m) ≤ H := by
    dsimp [U] at hbm
    field_simp at hbm ⊢
    linarith only [hbm]
  have hc : min 1 (b+a+m) ≤ b+L+m := (min_le_right _ _).trans (by linarith)
  linarith only [hfinal, mul_le_mul_of_nonneg_left hc ht.le]

lemma size {l L e t H a z : ℝ} (ht : 0 < t) (hHt : t+1 ≤ H)
    (hl₀ : 0 ≤ l) (hL₁ : L < 1) (he₀ : 0 ≤ e)
    (hl : l ≤ a) (hL : a ≤ L) (he : e ≤ z)
    (hs : (H-t*(1-L)/2)^2 < 4*t*((19/20+e-l/16)/(1-l)+t*(l*(l+e)/2+e^2))) :
    a/16+(1-a)*((H-t*(1-a)/2)^2/(4*t)-t*(a*(a+z)/2+z^2)) < 19/20+z := by
  have hla : 0 ≤ a := by linarith
  have h1 : 0 < 1-a := by linarith
  have h2 : 0 < 1-l := by linarith
  have frac : (19/20+e-l/16)/(1-l) ≤ (19/20+z-a/16)/(1-a) := by
    rw [div_le_div_iff₀ h2 h1]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 19/20+e-1/16 by linarith),
      mul_nonneg (sub_nonneg.mpr he) h2.le]
  have add : t*(l*(l+e)/2+e^2) ≤ t*(a*(a+z)/2+z^2) := by gcongr
  have sqle : (H-t*(1-a)/2)^2 ≤ (H-t*(1-L)/2)^2 := by
    apply pow_le_pow_left₀
    · nlinarith
    · linarith only [mul_le_mul_of_nonneg_left hL ht.le]
  have h : (H-t*(1-a)/2)^2/(4*t) <
      (19/20+z-a/16)/(1-a) + t*(a*(a+z)/2+z^2) := by
    rw [div_lt_iff₀ (by positivity : 0 < 4*t), mul_comm _ (4*t)]
    exact (sqle.trans_lt hs).trans_le (mul_le_mul_of_nonneg_left
      (add_le_add frac add) (by positivity))
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ h1] at h
  linarith only [h]

theorem valid {l L e E t H lo a z : ℝ}
    (test : Test l L e E t H lo)
    (hl : l ≤ a) (hL : a ≤ L) (he : e ≤ z) (hE : z ≤ E) : Good a z t H := by
  obtain ⟨hl₀, hL₁, he₀, ht, hHt, hother, hs, _⟩ := id test
  exact ⟨ht, hother, fun _ _ => gain hl hL he hE test,
    size ht hHt hl₀ hL₁ he₀ hl hL he hs⟩

theorem Tree.valid {a z : ℝ} {l L e E t : ℚ} {tree : Tree}
    (h : tree.check l L e E t = true)
    (hl : (l : ℝ) ≤ a) (hL : a ≤ L) (he : (e : ℝ) ≤ z) (hE : z ≤ E) :
    ∃ H : ℝ, Good a z t H := by
  induction tree generalizing l L e E with
  | box H lo =>
    exact ⟨H, Vol.valid (cast_test (of_decide_eq_true h)) hl hL he hE⟩
  | hor x y ihx ihy =>
    rw [Tree.check, Bool.and_eq_true] at h
    rcases le_total a (((l+L)/2 : ℚ) : ℝ) with hmid|hmid
    · exact ihx h.1 hl hmid he hE
    · exact ihy h.2 hmid hL he hE
  | ver x y ihx ihy =>
    rw [Tree.check, Bool.and_eq_true] at h
    rcases le_total z (((e+E)/2 : ℚ) : ℝ) with hmid|hmid
    · exact ihx h.1 hl hL he hmid
    · exact ihy h.2 hl hL hmid hE

/-- The real assertion (16) holds on the entire closed parameter rectangle. -/
theorem certificate (a z : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 43/250)
    (hz : 0 ≤ z) (hz' : z ≤ 1/4) :
    ∃ t H : ℝ, Good a z t H := by
  rcases le_total a (1/25 : ℝ) with h|h
  · refine ⟨((17/2 : ℚ) : ℝ), Tree.valid left_checked ?_ ?_ ?_ ?_⟩ <;> push_cast <;> assumption
  · refine ⟨((6 : ℚ) : ℝ), Tree.valid right_checked ?_ ?_ ?_ ?_⟩ <;> push_cast <;> assumption

end
end Diamond.Vol

/-! Finite counting in the reals. A link has a specified first and second end. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {A B C D : Finset V} {x : V}

def sz (A : Finset V) : ℝ := A.card

lemma sz_nn (A : Finset V) : 0 ≤ sz A := by unfold sz; positivity

lemma sz_le (h : A ⊆ B) : sz A ≤ sz B := by
  unfold sz
  exact_mod_cast card_le_card h

lemma sz_pos (h : A.Nonempty) : 0 < sz A := by
  unfold sz
  exact_mod_cast card_pos.mpr h

lemma one_le_sz (h : x ∈ A) : 1 ≤ sz A := by
  unfold sz
  exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨x,h⟩)

lemma sz_strict (h : sz A < sz B) : sz A + 1 ≤ sz B := by
  unfold sz at *
  have hn : A.card < B.card := by exact_mod_cast h
  exact_mod_cast hn

lemma sz_step (h : A ⊆ B) (hx : x ∈ B) (hn : x ∉ A) : sz A + 1 ≤ sz B := by
  have ht := sz_le (insert_subset hx h)
  simpa [sz, card_insert_of_notMem hn] using ht

@[simp] lemma sz_empty : sz (∅ : Finset V) = 0 := by simp [sz]
@[simp] lemma sz_singleton (x : V) : sz {x} = 1 := by simp [sz]

lemma sz_insert (h : x ∉ A) : sz (insert x A) = sz A + 1 := by
  simp [sz, card_insert_of_notMem h]

lemma sz_erase (h : x ∈ A) : sz (A.erase x) + 1 = sz A := by
  rw [← sz_insert (notMem_erase x A), insert_erase h]

lemma sz_union (h : Disjoint A B) : sz (A ∪ B) = sz A + sz B := by
  simp [sz, card_union_of_disjoint h]

lemma sz_union_inter (A B : Finset V) : sz (A ∪ B) + sz (A ∩ B) = sz A + sz B := by
  unfold sz
  exact_mod_cast card_union_add_card_inter A B

lemma sz_union_le (A B : Finset V) : sz (A ∪ B) ≤ sz A + sz B := by
  linarith only [sz_union_inter A B, sz_nn (A ∩ B)]

lemma sz_cover (h : A ⊆ B ∪ C) : sz A ≤ sz B + sz C :=
  (sz_le h).trans (sz_union_le B C)

lemma sz_diff (h : A ⊆ B) : sz (B \ A) = sz B - sz A := by
  simp [sz, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

lemma sz_split (A B : Finset V) : sz (A ∩ B) + sz (A \ B) = sz A := by
  rw [← sz_union (by rw [disjoint_left]; grind : Disjoint (A ∩ B) (A \ B))]
  congr 1
  ext
  grind

lemma sz_partition [Fintype V] (A B : Finset V) : sz (A ∩ B) + sz (A ∩ Bᶜ) = sz A := by
  rw [← sdiff_eq_inter_compl]
  exact sz_split A B

lemma sz_inter_left (A B : Finset V) : sz (A ∩ B) ≤ sz A := sz_le inter_subset_left
lemma sz_inter_right (A B : Finset V) : sz (A ∩ B) ≤ sz B := sz_le inter_subset_right

lemma sz_inter_union (A B C : Finset V) :
    sz (A ∩ B) + sz (A ∩ C) = sz (A ∩ (B ∪ C)) + sz (A ∩ (B ∩ C)) := by
  rw [inter_union_distrib_left, ← sz_union_inter]
  congr 2
  ext
  grind

lemma sz_sum_const (A : Finset V) (c : ℝ) : (∑ _ ∈ A, c) = sz A * c := by simp [sz]

lemma sum_upper {f : V → ℝ} {c : ℝ} (h : ∀ x ∈ A, f x ≤ c) :
    ∑ x ∈ A, f x ≤ sz A * c := by
  rw [← sz_sum_const]
  exact sum_le_sum h

lemma sum_lower {f : V → ℝ} {c : ℝ} (h : ∀ x ∈ A, c ≤ f x) :
    sz A * c ≤ ∑ x ∈ A, f x := by
  rw [← sz_sum_const]
  exact sum_le_sum h

lemma lower_extra {f : V → ℝ} {c k : ℝ} (hs : B ⊆ A)
    (h1 : ∀ x ∈ A, c ≤ f x) (h2 : ∀ x ∈ B, c + k ≤ f x) :
    sz A * c + sz B * k ≤ ∑ x ∈ A, f x := by
  have h := sum_lower (f := f) (A := A \ B) (fun x hx => h1 x (mem_sdiff.mp hx).1)
  rw [sz_diff hs] at h
  linarith only [h, sum_lower h2, sum_sdiff (f := f) hs]

lemma sz_sum_sq (A : Finset V) (f : V → ℝ) :
    (∑ x ∈ A, f x)^2 ≤ sz A * ∑ x ∈ A, (f x)^2 := by
  simpa [sz] using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f

lemma sz_filter (p : V → Prop) [DecidablePred p] (A : Finset V) :
    sz (A.filter p) = ∑ x ∈ A, if p x then (1:ℝ) else 0 := by simp [sz]

lemma sz_hit (A B : Finset V) : sz (A ∩ B) = ∑ y ∈ B, if y ∈ A then (1:ℝ) else 0 := by
  rw [sum_ite_mem, inter_comm]
  simp [sz]

def links (R : V → Finset V) (A B : Finset V) : ℝ := ∑ x ∈ A, sz (R x ∩ B)

def Sym (R : V → Finset V) : Prop := ∀ x y, y ∈ R x ↔ x ∈ R y

variable {R P : V → Finset V}

lemma links_eq (R : V → Finset V) (A B : Finset V) :
    links R A B = ∑ x ∈ A, ∑ y ∈ B, if y ∈ R x then (1:ℝ) else 0 := by
  simp only [links, sz_hit]

lemma Sym.comm (h : Sym R) (A B : Finset V) : links R A B = links R B A := by
  rw [links_eq, links_eq, sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [h x y]

lemma links_nn (R : V → Finset V) (A B : Finset V) : 0 ≤ links R A B :=
  sum_nonneg fun _ _ => sz_nn _

lemma links_le (R : V → Finset V) (A B : Finset V) : links R A B ≤ sz A * sz B :=
  sum_upper fun _ _ => sz_inter_right _ _

lemma links_mono (h : ∀ x, R x ⊆ P x) (hs : A ⊆ C) (ht : B ⊆ D) :
    links R A B ≤ links P C D := by
  exact (sum_le_sum (s := A) fun x _ => sz_le (inter_subset_inter (h x) ht)).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sz_nn _))

lemma links_sub (R : V → Finset V) (hs : A ⊆ C) (ht : B ⊆ D) :
    links R A B ≤ links R C D :=
  links_mono (fun _ => Subset.rfl) hs ht

lemma links_union (R : V → Finset V) (C : Finset V) (h : Disjoint A B) :
    links R (A ∪ B) C = links R A C + links R B C :=
  sum_union h

lemma links_partition (R : V → Finset V) (A B C : Finset V) :
    links R A C = links R (A ∩ B) C + links R (A \ B) C := by
  rw [← links_union _ _ (by rw [disjoint_left]; grind)]
  congr 1
  ext
  grind

lemma links_split (R : V → Finset V) (A B C : Finset V) :
    links R A B = links R A (B ∩ C) + links R A (B \ C) := by
  simp only [links, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have e : R x ∩ (B \ C) = (R x ∩ B) \ C := by ext; grind
  rw [e, ← inter_assoc, sz_split]

lemma links_zero (h : ∀ x ∈ A, ∀ y ∈ B, y ∉ R x) : links R A B = 0 := by
  rw [links_eq]
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right (h x hx y hy)

@[simp] lemma links_single (R : V → Finset V) (x : V) (A : Finset V) :
    links R {x} A = sz (R x ∩ A) := by simp [links]

section
variable [Fintype V]
@[simp] lemma links_all (R : V → Finset V) (A : Finset V) :
    links R A univ = ∑ x ∈ A, sz (R x) := by simp [links]

lemma links_compl (R : V → Finset V) (A B : Finset V) :
    links R A B + links R A Bᶜ = ∑ x ∈ A, sz (R x) := by
  simpa [sdiff_eq_inter_compl] using (links_split R A univ B).symm

lemma links_sides (R : V → Finset V) (A B C : Finset V) :
    links R A C = links R (A ∩ B) C + links R (A ∩ Bᶜ) C := by
  rw [← sdiff_eq_inter_compl]
  exact links_partition R A B C

lemma links_parts (R : V → Finset V) (A B C : Finset V) :
    links R A B = links R A (B ∩ C) + links R A (B ∩ Cᶜ) := by
  rw [← sdiff_eq_inter_compl]
  exact links_split R A B C

end
end
end Diamond

/-! A regular host described by closed stars, and arbitrary selections of edges. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

structure Host (V : Type*) where
  n : ℕ
  S : V → Finset V
  self : ∀ x, x ∈ S x
  sym : Sym S
  card : ∀ x, (S x).card = n + 1

abbrev Edges (V : Type*) := Finset (Sym2 V)

variable (G : Host V) (F : Edges V)
namespace Host

def d : ℝ := G.n
def M : ℝ := G.d + 1
def K : ℝ := G.M * G.d / 2
def pal : ℕ := (G.n + 1).choose 2

lemma d_nn : 0 ≤ G.d := by unfold d; positivity
lemma M_pos : 0 < G.M := by unfold M; linarith [G.d_nn]
lemma two_K : 2 * G.K = G.M * G.d := by unfold K; ring

lemma cast_pal : (G.pal : ℝ) = G.K := by
  have h : 2 * G.pal = (G.n+1)*G.n := by
    rw [pal, Nat.choose_two_right, Nat.add_sub_cancel]
    have he : 2 ∣ (G.n+1)*G.n := by
      rcases Nat.even_or_odd G.n with ⟨k,h⟩|⟨k,h⟩
      · exact dvd_mul_of_dvd_right ⟨k,by omega⟩ _
      · exact dvd_mul_of_dvd_left ⟨k+1,by omega⟩ _
    exact Nat.mul_div_cancel' he
  have h' : 2 * (G.pal : ℝ) = (G.n+1:ℝ) * G.n := by exact_mod_cast h
  unfold K M d
  linarith

@[simp] lemma sz_S (x : V) : sz (G.S x) = G.M := by simp [sz, card, M, d]
def W (u v : V) := G.S u ∩ G.S v
def U (u v : V) := G.S u ∪ G.S v
def P (u v : V) := G.U u v \ G.W u v
def t (u v : V) := sz (G.S u \ G.S v)

lemma W_comm (u v : V) : G.W u v = G.W v u := inter_comm _ _
lemma U_comm (u v : V) : G.U u v = G.U v u := union_comm _ _
lemma P_comm (u v : V) : G.P u v = G.P v u := by rw [P, P, W_comm, U_comm]
lemma W_sub (u v : V) : G.W u v ⊆ G.U u v := by unfold W U; grind
lemma P_sub (u v : V) : G.P u v ⊆ G.U u v := sdiff_subset
lemma sz_W (u v : V) : sz (G.W u v) = G.M - G.t u v := by
  unfold W t
  linarith only [sz_split (G.S u) (G.S v), G.sz_S u]
lemma t_comm (u v : V) : G.t u v = G.t v u := by
  linarith only [G.sz_W u v, G.sz_W v u, congrArg sz (G.W_comm u v)]
lemma sz_U (u v : V) : sz (G.U u v) = G.M + G.t u v := by
  have h := sz_union_inter (G.S u) (G.S v)
  change sz (G.U u v) + sz (G.W u v) = _ at h
  rw [sz_W, sz_S, sz_S] at h
  linarith
lemma sz_P (u v : V) : sz (G.P u v) = 2 * G.t u v := by
  rw [P, sz_diff (G.W_sub u v), sz_U, sz_W]
  ring
lemma t_nn (u v : V) : 0 ≤ G.t u v := sz_nn _

/-- In a conflict, one end lies in both stars and the other in at least one. -/
def sees (e f : Sym2 V) : Prop :=
  ∃ a b x y, e = s(a,b) ∧ f = s(x,y) ∧ x ∈ G.S a ∧ x ∈ G.S b ∧ y ∈ G.S a

lemma sees_sym {e f : Sym2 V} (h : G.sees e f) : G.sees f e := by
  obtain ⟨a,b,x,y,rfl,rfl,h1,h2,h3⟩ := h
  exact ⟨x,y,a,b,rfl,rfl,(G.sym a x).mp h1,(G.sym a y).mp h3,(G.sym b x).mp h2⟩

lemma sees_iff (a b x y : V) :
    G.sees s(a,b) s(x,y) ↔
    x ∈ G.W a b ∧ y ∈ G.U a b ∨ y ∈ G.W a b ∧ x ∈ G.U a b := by
  simp only [W, U, mem_inter, mem_union]
  constructor
  · rintro ⟨a',b',x',y',h,k,h1,h2,h3⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases Sym2.eq_iff.mp k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  · rintro (⟨⟨h,k⟩,l|l⟩|⟨⟨h,k⟩,l|l⟩)
    · exact ⟨a,b,x,y,rfl,rfl,h,k,l⟩
    · exact ⟨b,a,x,y,Sym2.eq_swap,rfl,k,h,l⟩
    · exact ⟨a,b,y,x,rfl,Sym2.eq_swap,h,k,l⟩
    · exact ⟨b,a,y,x,Sym2.eq_swap,Sym2.eq_swap,k,h,l⟩

def closed (e : Sym2 V) := F.filter (G.sees e)
def h (u v : V) := sz (G.closed F s(u,v))

def Valid : Prop := ∀ ⦃u v⦄, s(u,v) ∈ F → u ≠ v ∧ v ∈ G.S u

structure Core : Prop where
  ok : G.Valid F
  high : ∀ ⦃u v⦄, s(u,v) ∈ F → G.K + 1 ≤ G.h F u v
end Host

variable {F} {G} {A B : Edges V} {x y u v : V}
lemma flip (h : s(x,y) ∈ F) : s(y,x) ∈ F := by rwa [Sym2.eq_swap]

lemma Host.Valid.sub (h : G.Valid F) (h' : A ⊆ F) : G.Valid A := fun _ _ e => h (h' e)
lemma Host.Valid.first (h : G.Valid F) (e : s(u,v) ∈ F) : u ∈ G.W u v :=
  mem_inter.mpr ⟨G.self _,(h (flip e)).2⟩
lemma Host.Valid.second (h : G.Valid F) (e : s(u,v) ∈ F) : v ∈ G.W u v :=
  mem_inter.mpr ⟨(h e).2,G.self _⟩
lemma Host.Valid.refl (h : G.Valid F) {e : Sym2 V} (he : e ∈ F) : G.sees e e := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨u,v,u,v,rfl,rfl,G.self _,(h (flip he)).2,(h he).2⟩

variable [Fintype V]

def N (F : Edges V) (x : V) : Finset V := univ.filter fun y => s(x,y) ∈ F
def supp (F : Edges V) : Finset V := univ.filter fun x => ∃ y, s(x,y) ∈ F

@[simp] lemma mem_N : y ∈ N F x ↔ s(x,y) ∈ F := by simp [N]
@[simp] lemma mem_supp : x ∈ supp F ↔ ∃ y, s(x,y) ∈ F := by simp [supp]
lemma mem_left (h : s(x,y) ∈ F) : x ∈ supp F := mem_supp.mpr ⟨y,h⟩
lemma mem_right (h : s(x,y) ∈ F) : y ∈ supp F := mem_left (flip h)
lemma N_supp (F : Edges V) (x : V) : N F x ⊆ supp F :=
  fun _ h => mem_right (mem_N.mp h)
lemma N_sym (F : Edges V) : Sym (N F) := by
  intro x y
  rw [mem_N, mem_N, Sym2.eq_swap]
lemma N_sub (h : A ⊆ F) (x : V) : N A x ⊆ N F x := fun _ e => mem_N.mpr (h (mem_N.mp e))
lemma supp_sub (h : A ⊆ F) : supp A ⊆ supp F := by
  intro x hx
  obtain ⟨y,hy⟩ := mem_supp.mp hx
  exact mem_left (h hy)

namespace Host

def δ (G : Host V) (F : Edges V) (x : V) : ℝ := G.d - sz (N F x)

lemma Valid.ng (h : G.Valid F) (x : V) : N F x ⊆ G.S x :=
  fun _ hy => (h (mem_N.mp hy)).2

lemma Valid.no (h : G.Valid F) (x : V) : x ∉ N F x := fun he => (h (mem_N.mp he)).1 rfl

lemma Valid.degree (h : G.Valid F) (x : V) : sz (N F x) ≤ G.d := by
  have hn := sz_step (h.ng x) (G.self x) (h.no x)
  rw [G.sz_S, M] at hn
  linarith

lemma Valid.nn (h : G.Valid F) (x : V) : 0 ≤ G.δ F x := sub_nonneg.mpr (h.degree x)

lemma Valid.missing (h : G.Valid F) (x : V) :
    sz (G.S x \ insert x (N F x)) = G.δ F x := by
  rw [sz_diff (insert_subset (G.self x) (h.ng x)), sz_S, sz_insert (h.no x), M, δ]
  ring

lemma Valid.slots (h : G.Valid F) {A : Finset V} (x : V)
    (ha : A ⊆ G.S x) (hx : x ∉ A) : sz A ≤ G.δ F x + sz (N F x ∩ A) := by
  rw [← h.missing]
  apply sz_cover
  grind

lemma Valid.miss (h : G.Valid F) {A : Finset V} (x : V)
    (hx : x ∉ A) : sz (G.S x ∩ A) ≤ G.δ F x + sz (N F x ∩ A) := by
  rw [← h.missing]
  apply sz_cover
  grind

lemma Valid.offdiag (h : G.Valid F) (A : Finset V) :
    links (N F) A A ≤ sz A * (sz A - 1) := by
  refine sum_upper fun x hx => ?_
  have hs := sz_step (inter_subset_right (s₁ := N F x)) hx
    (show x ∉ N F x ∩ A by simp [h.no x])
  linarith

end Host
end
end Diamond

/-! Double counting a closed conflict neighborhood. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u v x y : V}

def arcs (F : Edges V) : Finset (V × V) :=
  (univ ×ˢ univ).filter fun p => s(p.1,p.2) ∈ F

@[simp] lemma mem_arcs {p : V × V} : p ∈ arcs F ↔ s(p.1,p.2) ∈ F := by simp [arcs]

lemma sum_arcs (F : Edges V) (f : V → V → ℝ) :
    (∑ p ∈ arcs F, f p.1 p.2) = ∑ x, ∑ y ∈ N F x, f x y := by
  simp only [arcs, sum_filter, sum_product, N]

lemma Host.Valid.arcs_sum (h : G.Valid F) (f : Sym2 V → ℝ) :
    (∑ p ∈ arcs F, f s(p.1,p.2)) = 2 * ∑ e ∈ F, f e := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1,p.2))
    (t := F) (fun _ hp => mem_arcs.mp hp) (fun p => f s(p.1,p.2)), mul_sum]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hn := (h he).1
    have hp : (x,y) ≠ (y,x) := by simp [hn]
    have hs : ((arcs F).filter fun p => s(p.1,p.2) = s(x,y)) = {(x,y),(y,x)} := by
      ext ⟨a,b⟩
      simp only [mem_filter, mem_arcs, mem_insert, mem_singleton]
      rw [and_iff_right_of_imp (by intro heq; rwa [heq]), Sym2.eq_iff]
      simp
    rw [hs, sum_pair hp, Sym2.eq_swap (a := y), two_mul]

lemma Host.Valid.hand (h : G.Valid F) :
    (∑ x, sz (N F x)) = 2*sz F := by
  have ht := h.arcs_sum (fun _ => 1)
  rw [sum_arcs F (fun _ _ => 1)] at ht
  simpa [sz] using ht

lemma Host.Valid.hand_on (h : G.Valid F) {A : Finset V} (hs : supp F ⊆ A) :
    (∑ x ∈ A, sz (N F x)) = 2*sz F := by
  rw [← h.hand]
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  have hz : N F x = ∅ := eq_empty_of_forall_notMem fun _ e => hx (hs (mem_left (mem_N.mp e)))
  rw [hz, sz_empty]

lemma Host.Valid.internal (h : G.Valid F) {A : Finset V} (hs : supp F ⊆ A) :
    links (N F) A A = 2*sz F := by
  rw [← h.hand_on hs]
  exact sum_congr rfl fun x _ => by rw [inter_eq_left.mpr ((N_supp F x).trans hs)]

lemma links_arcs (F : Edges V) (A B : Finset V) : links (N F) A B =
    ∑ p ∈ arcs F, if p.1 ∈ A ∧ p.2 ∈ B then (1:ℝ) else 0 := by
  rw [sum_arcs F (fun x y => if x ∈ A ∧ y ∈ B then (1:ℝ) else 0)]
  have e : (∑ x ∈ A, sz (N F x ∩ B)) =
      ∑ x, if x ∈ A then sz (N F x ∩ B) else 0 := by rw [sum_ite_mem, univ_inter]
  rw [links, e]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · simp only [hx, true_and, ite_true, sum_ite_mem, sz_sum_const, mul_one]
  · simp [hx]

namespace Host

lemma Valid.count (h : G.Valid F) (u v : V) : 2 * G.h F u v =
    ∑ p ∈ arcs F, if G.sees s(u,v) s(p.1,p.2) then (1:ℝ) else 0 := by
  rw [Host.h, closed, sz_filter]
  exact (h.arcs_sum (fun e => if G.sees s(u,v) e then 1 else 0)).symm

lemma Valid.eq (h : G.Valid F) (u v : V) :
    2 * G.h F u v = links (N F) (G.W u v) (G.U u v) + links (N F) (G.W u v) (G.P u v) := by
  rw [h.count, (N_sym F).comm (G.W u v) (G.P u v), links_arcs, links_arcs, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hy : p.2 ∈ G.W u v → p.2 ∈ G.U u v := fun h => G.W_sub _ _ h
  simp only [sees_iff, P, mem_sdiff]
  split_ifs <;> grind

lemma Valid.center (h : G.Valid F) (u v : V) :
    2 * G.h F u v = links (N F) (G.W u v) (G.W u v) + 2*links (N F) (G.W u v) (G.P u v) := by
  rw [h.eq, links_split (N F) (G.W u v) (G.U u v) (G.W u v),
    inter_eq_right.mpr (G.W_sub _ _), P]
  ring

lemma Valid.star (h : G.Valid F) (u v : V) :
    2 * G.h F u v = links (N F) (G.S v) (G.S v) -
      links (N F) (G.S v \ G.S u) (G.S v \ G.S u) +
      2*links (N F) (G.W u v) (G.S u \ G.S v) := by
  have w : G.S v = G.W u v ∪ (G.S v \ G.S u) := by ext; simp only [W]; grind
  have wp : G.P u v = (G.S v \ G.S u) ∪ (G.S u \ G.S v) := by ext; simp only [W,U,P]; grind
  have hw : Disjoint (G.W u v) (G.S v \ G.S u) := by rw [disjoint_left]; unfold W; grind
  have hp : Disjoint (G.S v \ G.S u) (G.S u \ G.S v) := by rw [disjoint_left]; grind
  have decomp (T : Finset V) : links (N F) T (G.S v) =
      links (N F) T (G.W u v) + links (N F) T (G.S v \ G.S u) := by
    rw [links_split _ T (G.S v) (G.S u), inter_comm]
    rfl
  have d1 : links (N F) (G.S v) (G.S v) = links (N F) (G.W u v) (G.W u v) +
      2 * links (N F) (G.W u v) (G.S v \ G.S u) +
      links (N F) (G.S v \ G.S u) (G.S v \ G.S u) := by
    calc
      _ = links (N F) (G.W u v) (G.S v) + links (N F) (G.S v \ G.S u) (G.S v) := by
        rw [← links_union _ _ hw, ← w]
      _ = _ := by
        rw [decomp, decomp, (N_sym F).comm (G.S v \ G.S u) (G.W u v)]
        ring
  rw [h.center, d1, (N_sym F).comm (G.W u v) (G.P u v), wp, links_union _ _ hp,
    (N_sym F).comm (G.S v \ G.S u) (G.W u v),
    (N_sym F).comm (G.S u \ G.S v) (G.W u v)]
  ring

lemma Valid.star_le (h : G.Valid F) (u v : V) :
    2 * G.h F u v ≤ links (N F) (G.S v) (G.S v) +
      2*links (N F) (G.S u \ G.S v) (G.W u v) := by
  rw [h.star, (N_sym F).comm (G.W u v) (G.S u \ G.S v)]
  linarith only [links_nn (N F) (G.S v \ G.S u) (G.S v \ G.S u)]

end Host
end
end Diamond

/-! The closed-count identity and loss budget of Section 1. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]
variable (G : Host V) (F : Edges V) (u v : V)

def slots (x : V) := G.d - sz (N F x ∩ G.U u v)
def misses := sz (G.W u v) * sz (G.P u v) - links (N F) (G.W u v) (G.P u v)
def loss := (∑ x ∈ G.W u v, G.slots F u v x) + G.misses F u v

lemma slot_ge (x : V) : G.δ F x ≤ G.slots F u v x :=
  sub_le_sub_left (sz_inter_left _ _) _

variable {G F u v}

lemma Valid.slot_nn (h : G.Valid F) (u v x : V) : 0 ≤ G.slots F u v x :=
  (h.nn _).trans (G.slot_ge F _ _ _)

lemma Valid.formula (h : G.Valid F) (u v : V) :
    2*(G.h F u v - G.K) =
      G.t u v*(G.d - 2*G.t u v) - (G.loss F u v - 2*G.t u v) := by
  have hl : G.loss F u v =
      sz (G.W u v)*(G.d + sz (G.P u v)) - 2*G.h F u v := by
    unfold loss Host.slots
    simp only [sum_sub_distrib, sz_sum_const, misses, h.eq, links]
    ring
  rw [hl, sz_W, sz_P, K, M]
  ring

lemma Valid.forced (h : G.Valid F) {y : V} (hy : y ∈ G.P u v) :
    ∃ z, (z = u ∨ z = v) ∧ y ∉ G.S z ∧ z ∉ N F y := by
  have ht : y ∉ G.S u ∨ y ∉ G.S v := by
    simp only [P, W, mem_sdiff, mem_inter] at hy
    tauto
  rcases ht with hu|hv
  · exact ⟨u,Or.inl rfl,hu, fun he => hu (h (flip (mem_N.mp he))).2⟩
  · exact ⟨v,Or.inr rfl,hv, fun he => hv (h (flip (mem_N.mp he))).2⟩

lemma Valid.private_cap (h : G.Valid F) {A B : Finset V}
    (hu : u ∈ A) (hv : v ∈ A) (hp : B ⊆ G.P u v) :
    links (N F) A B ≤ sz B * (sz A - 1) := by
  rw [(N_sym F).comm]
  refine sum_upper fun y hy => ?_
  obtain ⟨z,hz,_,hn⟩ := h.forced (hp hy)
  have hs := sz_step (inter_subset_right (s₁ := N F y))
    (show z ∈ A by rcases hz with rfl|rfl <;> assumption)
    (show z ∉ N F y ∩ A by simp [hn])
  linarith

lemma Valid.forced_le (h : G.Valid F) (e : s(u,v) ∈ F) :
    2*G.t u v ≤ G.misses F u v := by
  have hs := h.private_cap (h.first e) (h.second e) (Subset.rfl : G.P u v ⊆ _)
  unfold misses
  rw [sz_P] at hs ⊢
  linarith

/-- Private misses away from the two mandatory endpoint charges. -/
lemma Valid.misses_off (h : G.Valid F) (e : s(u,v) ∈ F) {A B : Finset V}
    (ha : A ⊆ G.W u v) (hb : B ⊆ G.P u v) (hu : u ∉ A) (hv : v ∉ A) :
    sz A * sz B - links G.S A B ≤ G.misses F u v - 2*G.t u v := by
  have dis : Disjoint A (G.W u v \ A) := by rw [disjoint_left]; grind
  have sub : A ∪ (G.W u v \ A) = G.W u v := by ext; grind
  have h1 := h.private_cap (mem_sdiff.mpr ⟨h.first e,hu⟩)
    (mem_sdiff.mpr ⟨h.second e,hv⟩) (Subset.rfl : G.P u v ⊆ _)
  have h2 := links_union (N F) (G.P u v) dis
  rw [sub] at h2
  have h3 := links_split (N F) A (G.P u v) B
  rw [inter_eq_right.mpr hb] at h3
  have h4 := links_le (N F) A (G.P u v \ B)
  have h5 : links (N F) A B ≤ links G.S A B := links_mono h.ng Subset.rfl Subset.rfl
  rw [sz_diff ha] at h1
  rw [sz_diff hb] at h4
  unfold misses
  linarith only [h1,h2,h3,h4,h5,G.sz_P u v]

lemma Valid.loss_lower (h : G.Valid F) (e : s(u,v) ∈ F)
    {μ : ℝ} (hμ : ∀ x, μ ≤ G.δ F x) :
    μ*(G.M-G.t u v) ≤ G.loss F u v - 2*G.t u v := by
  have hs := sum_lower (A := G.W u v) (f := G.slots F u v)
    (fun x _ => (hμ x).trans (G.slot_ge F u v x))
  rw [sz_W] at hs
  unfold loss
  linarith only [hs,h.forced_le e]

lemma Valid.local_bound (h : G.Valid F) (e : s(u,v) ∈ F) :
    2*(G.h F u v - G.K) ≤ G.t u v*(G.d-2*G.t u v) := by
  rw [h.formula]
  linarith only [h.loss_lower e h.nn]

lemma Valid.global_bound (h : G.Valid F) (e : s(u,v) ∈ F) :
    G.h F u v ≤ G.K + G.d^2/16 := by
  linarith only [h.local_bound e, sq_nonneg (G.t u v-G.d/4)]

lemma Core.budget (h : G.Core F) (e : s(u,v) ∈ F) :
    G.loss F u v - 2*G.t u v ≤ G.t u v*(G.d-2*G.t u v)-2 := by
  linarith only [h.high e, h.ok.formula u v]

lemma Core.relax (h : G.Core F) (e : s(u,v) ∈ F) :
    G.loss F u v ≤ G.t u v*(G.M-15*G.t u v/8) := by
  rw [M]
  linarith only [h.budget e, sq_nonneg (G.t u v-4)]

lemma Core.max_loss (h : G.Core F) (e : s(u,v) ∈ F) :
    G.loss F u v ≤ 2*G.M^2/15 := by
  linarith only [h.relax e, sq_nonneg (G.t u v-4*G.M/15)]

lemma Core.t_pos (h : G.Core F) (e : s(u,v) ∈ F) : 0 < G.t u v := by
  by_contra! ht
  have hz := le_antisymm ht (G.t_nn _ _)
  have hh := h.ok.local_bound e
  rw [hz, zero_mul] at hh
  linarith only [h.high e, hh]

lemma Core.t_lt (h : G.Core F) (e : s(u,v) ∈ F) : 2*G.t u v < G.d := by
  by_contra! ht
  linarith only [h.high e,h.ok.local_bound e,
    mul_nonpos_of_nonneg_of_nonpos (G.t_nn u v) (sub_nonpos.mpr ht)]

lemma Core.t_int (h : G.Core F) (e : s(u,v) ∈ F) : 2*G.t u v + 1 ≤ G.d := by
  have ht := h.t_lt e
  unfold t sz d at *
  have hn : 2 * (G.S u \ G.S v).card < G.n := by exact_mod_cast ht
  exact_mod_cast hn

lemma Core.degree (h : G.Core F) (e : s(u,v) ∈ F) : 4 ≤ G.d := by
  have hd : 3 < G.d := by
    by_contra! ht
    linarith only [h.high e, h.ok.global_bound e, pow_le_pow_left₀ G.d_nn ht 2]
  unfold d at *
  have hn : 3 < G.n := by exact_mod_cast hd
  exact_mod_cast hn

lemma Core.constants (h : G.Core F) (e : s(u,v) ∈ F)
    {μ : ℝ} (hμ : ∀ x, μ ≤ G.δ F x) (hn : 0 ≤ μ) :
    μ ≤ 43/250*G.d ∧ G.t u v + μ ≤ 67/125*G.d := by
  have hs := h.ok.loss_lower e hμ
  rw [M] at hs
  have hp := h.budget e
  have ht : 0 ≤ G.d-G.t u v := by linarith only [h.t_lt e, G.d_nn]
  constructor
  · by_contra! bad
    linarith only [hs, hp, hn, mul_le_mul_of_nonneg_right bad.le ht,
      sq_nonneg (G.t u v - 293/1000*G.d), sq_nonneg G.d]
  · by_contra! bad
    linarith only [hs, hp, hn, mul_le_mul_of_nonneg_right bad.le ht,
      sq_nonneg (G.t u v - 317/750*G.d), sq_nonneg G.d]

end
end Diamond.Host

/-! The two root-edge inequalities, including boundary links counted twice or
not used at all. Section 2 of the proof. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def mid (G : Host V) (u v z : V) := G.W u v ∩ G.S z
def side (G : Host V) (u v z : V) := (G.W u v \ G.S z).erase u
def inside (G : Host V) (v z : V) := G.S v \ G.S z
def used (G : Host V) (F : Edges V) (u v x : V) :=
  if x ∈ G.S u then sz (N F x ∩ (G.S u \ G.S v)) else 0
def waste (G : Host V) (F : Edges V) (u v z x : V) :=
  if x ∈ G.side u v z then sz (N F x \ G.U u v) else 0

variable {G : Host V} {F : Edges V} {u v z x : V}

omit [Fintype V] in
lemma side_mem : x ∈ G.side u v z ↔ x ≠ u ∧ (x ∈ G.S u ∧ x ∈ G.S v) ∧ x ∉ G.S z := by
  simp [side, W]
omit [Fintype V] in
lemma side_sub (G : Host V) (u v z : V) : G.side u v z ⊆ G.inside v z := by
  unfold side inside W
  grind

lemma used_sum (G : Host V) (F : Edges V) (u v : V) :
    (∑ x ∈ G.S v, G.used F u v x) = links (N F) (G.W u v) (G.S u \ G.S v) := by
  unfold used
  rw [sum_ite_mem, inter_comm]
  rfl

lemma waste_sum (G : Host V) (F : Edges V) (u v z : V) :
    (∑ x ∈ G.S v, G.waste F u v z x) =
    ∑ x ∈ G.side u v z, sz (N F x \ G.U u v) := by
  unfold waste
  rw [sum_ite_mem, inter_eq_right.mpr ((G.side_sub _ _ _).trans sdiff_subset)]

lemma boundary_single (G : Host V) (F : Edges V) (u v z x : V) :
    G.used F u v x + G.waste F u v z x ≤ sz (N F x \ G.S v) := by
  have h1 : G.used F u v x ≤ sz (N F x ∩ (G.S u \ G.S v)) := by
    unfold used
    split <;> first | exact le_rfl | exact sz_nn _
  have h2 : G.waste F u v z x ≤ sz (N F x \ G.U u v) := by
    unfold waste
    split <;> first | exact le_rfl | exact sz_nn _
  apply (add_le_add h1 h2).trans
  rw [← sz_union (by rw [disjoint_left]; unfold U; grind)]
  exact sz_le (by unfold U; grind)

lemma boundary_row (G : Host V) (F : Edges V) (u v z : V) {x : V} (hx : x ∈ G.S v) :
    G.used F u v x + G.waste F u v z x + (G.used F z v x + G.waste F z v u x) ≤
    sz (N F x \ G.S v) + if x ∈ G.mid u v z then sz (G.W u z \ G.S v) else 0 := by
  by_cases hu : x ∈ G.S u
  · by_cases hz : x ∈ G.S z
    · have hi : x ∈ G.mid u v z := by simp [mid, W, hx, hu, hz]
      simp only [hi, used, waste, hu, hz, side_mem, not_true_eq_false, and_false, ite_false,
        ite_true, add_zero]
      rw [← sz_union_inter]
      exact add_le_add (sz_le (by grind)) (sz_le (by unfold W; grind))
    · have hi : x ∉ G.mid u v z := by simp [mid, hz]
      have hv : x ∉ G.side z v u := by simp [side_mem, hz]
      simpa only [hi, used, waste, hz, hv, ite_false, add_zero] using
        G.boundary_single F u v z x
  · have hi : x ∉ G.mid u v z := by simp [mid, W, hu]
    have hv : x ∉ G.side u v z := by simp [side_mem, hu]
    simpa only [hi, used, waste, hu, hv, ite_false, zero_add, add_zero] using
      G.boundary_single F z v u x

lemma Core.boundary (h : G.Core F) (e : s(u,v) ∈ F) (f : s(z,v) ∈ F) :
    2 + (∑ x ∈ G.S v, G.δ F x) +
      (links (N F) (G.inside v z) (G.inside v z) + links (N F) (G.inside v u) (G.inside v u))/2 +
      (∑ x ∈ G.side u v z, sz (N F x \ G.U u v)) +
      (∑ x ∈ G.side z v u, sz (N F x \ G.U z v)) ≤
      sz (G.mid u v z) * sz (G.W u z \ G.S v) := by
  have hs := sum_le_sum (s := G.S v) (fun x hx => G.boundary_row F u v z hx)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_mem,
    inter_eq_right.mpr (show G.mid u v z ⊆ G.S v by unfold mid W; grind), sz_sum_const,
    used_sum, used_sum, waste_sum, waste_sum] at hs
  have tot : (∑ x ∈ G.S v, G.δ F x) + links (N F) (G.S v) (G.S v) +
      (∑ x ∈ G.S v, sz (N F x \ G.S v)) = G.M*G.d := by
    rw [← G.sz_S v, ← sz_sum_const]
    unfold links δ
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by linarith only [sz_split (N F x) (G.S v)]
  unfold inside
  linarith only [hs, tot, h.high e, h.high f, h.ok.star u v, h.ok.star z v, G.two_K]

lemma Core.two_base (h : G.Core F) (e : s(u,v) ∈ F) (f : s(z,v) ∈ F) {μ : ℝ}
    (hμ : ∀ x, μ ≤ G.δ F x) :
    G.M*μ+2 ≤ sz (G.mid u v z) * sz (G.W u z \ G.S v) := by
  have hd := sum_lower (A := G.S v) (f := G.δ F) (fun x _ => hμ x)
  rw [sz_S] at hd
  linarith only [hd,h.boundary e f, links_nn (N F) (G.inside v z) (G.inside v z),
    links_nn (N F) (G.inside v u) (G.inside v u),
    sum_nonneg (s := G.side u v z) (fun x _ => sz_nn (N F x \ G.U u v)),
    sum_nonneg (s := G.side z v u) (fun x _ => sz_nn (N F x \ G.U z v))]

omit [Fintype V] in
lemma mid_total (G : Host V) (u v z : V) :
    sz (G.mid u v z) + sz (G.W u z \ G.S v) = sz (G.W u z) := by
  rw [show G.mid u v z = G.W u z ∩ G.S v by ext; unfold mid W; grind]
  exact sz_split _ _

lemma Core.two_sq (h : G.Core F) (e : s(u,v) ∈ F) (f : s(z,v) ∈ F) {μ : ℝ}
    (hμ : ∀ x, μ ≤ G.δ F x) : 4*(G.M*μ+2) ≤ sz (G.W u z)^2 := by
  rw [← G.mid_total u v z]
  linarith only [h.two_base e f hμ, sq_nonneg (sz (G.mid u v z) - sz (G.W u z \ G.S v))]

end
end Diamond.Host

/-! Charging each private side of a length-two path. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def good (G : Host V) (u v z : V) := (G.S u \ G.side u v z) ∪ G.side z v u
def cost (G : Host V) (F : Edges V) (u v z x : V) :=
  G.d - sz (N F x ∩ G.good u v z)
def σ (G : Host V) (u z : V) : ℝ := if u ∈ G.S z then 0 else 1

variable {G : Host V} {F : Edges V} {u v z x y : V}

omit [Fintype V] in
lemma σ_comm (G : Host V) (u z : V) : G.σ u z = G.σ z u := by
  simp only [σ, G.sym z u]

lemma Valid.cost_nn (h : G.Valid F) (u v z x : V) : 0 ≤ G.cost F u v z x :=
  sub_nonneg.mpr ((sz_inter_left _ _).trans (h.degree _))

lemma Valid.cost_le (h : G.Valid F) (hx : x ∈ G.side u v z) :
    G.cost F u v z x ≤ G.δ F x + sz (N F x ∩ (G.inside v z).erase u) +
      sz (N F x \ G.U u v) := by
  have cover : N F x ⊆ (N F x ∩ G.good u v z) ∪
      ((N F x ∩ (G.inside v z).erase u) ∪ (N F x \ G.U u v)) := by
    intro a ha
    have hz : a ≠ z := by
      intro e
      subst a
      exact (side_mem.mp hx).2.2 (h (flip (mem_N.mp ha))).2
    have hu := G.self u
    simp only [good, inside, U, mem_union, mem_inter, mem_erase, mem_sdiff, side_mem]
    grind
  unfold cost δ
  linarith only [sz_cover cover, sz_union_le (N F x ∩ (G.inside v z).erase u)
    (N F x \ G.U u v)]

lemma Valid.charges (h : G.Valid F) (u v z : V) :
    (∑ x ∈ G.side u v z, G.cost F u v z x) ≤
      (∑ x ∈ G.side u v z, G.δ F x) +
      links (N F) ((G.inside v z).erase u) ((G.inside v z).erase u) +
      (∑ x ∈ G.side u v z, sz (N F x \ G.U u v)) := by
  have hs := sum_le_sum (s := G.side u v z) (fun _ hx => h.cost_le hx)
  rw [sum_add_distrib, sum_add_distrib] at hs
  have hsub : G.side u v z ⊆ (G.inside v z).erase u := by unfold side inside W; grind
  exact hs.trans (add_le_add_left (add_le_add_right (links_sub (N F) hsub Subset.rfl) _) _)

lemma erase_links (F : Edges V) {A : Finset V} (hu : u ∈ A) :
    links (N F) (A.erase u) (A.erase u) + 2*sz (N F u ∩ A.erase u) ≤
    links (N F) A A := by
  have he (B : Finset V) : links (N F) A B =
      sz (N F u ∩ B) + links (N F) (A.erase u) B := by
    unfold links
    exact (add_sum_erase _ _ hu).symm
  rw [he, (N_sym F).comm _ A, he]
  linarith only [sz_le (inter_subset_inter (s := N F u) Subset.rfl (erase_subset u A))]

lemma Valid.side_cost (h : G.Valid F) (e : s(u,v) ∈ F) (z : V) :
    (∑ x ∈ G.side u v z, G.cost F u v z x) + 2*G.σ u z*sz (G.side u v z) ≤
      2*(∑ x ∈ G.W u v \ G.S z, G.δ F x) +
      links (N F) (G.inside v z) (G.inside v z) +
      (∑ x ∈ G.side u v z, sz (N F x \ G.U u v)) := by
  have hn := sum_nonneg (s := G.side u v z) (fun x _ => h.nn x)
  have ch := h.charges u v z
  by_cases hu : u ∈ G.S z
  · have hsub : G.side u v z ⊆ G.W u v \ G.S z := erase_subset _ _
    have hle := sum_le_sum_of_subset_of_nonneg (f := G.δ F) hsub (fun x _ _ => h.nn x)
    have he := links_sub (N F) (erase_subset u (G.inside v z)) (erase_subset u (G.inside v z))
    rw [σ, ite_eq_left hu]
    linarith only [ch,hn,hle,he]
  · have hs := h.slots u (show G.side u v z ⊆ G.S u by unfold side W; grind)
      (show u ∉ G.side u v z by simp [side_mem])
    have hi : u ∈ G.inside v z := mem_sdiff.mpr ⟨(h (flip e)).2,hu⟩
    have hd : u ∈ G.W u v \ G.S z := mem_sdiff.mpr ⟨h.first e,hu⟩
    have he := erase_links F hi
    have hadd : G.δ F u + ∑ x ∈ G.side u v z, G.δ F x =
        ∑ x ∈ G.W u v \ G.S z, G.δ F x := add_sum_erase _ _ hd
    have hsub : G.side u v z ⊆ (G.inside v z).erase u := by unfold side inside W; grind
    have hm' := sz_le (inter_subset_inter (show N F u ⊆ N F u from Subset.rfl) hsub)
    rw [σ, ite_eq_right hu]
    linarith only [ch,hn,hs,he,hadd,hm']

lemma Core.side_total (h : G.Core F) (e : s(u,v) ∈ F) (f : s(z,v) ∈ F) :
    (∑ x ∈ G.side u v z, G.cost F u v z x) + (∑ x ∈ G.side z v u, G.cost F z v u x) +
    2*G.σ u z*(sz (G.side u v z) + sz (G.side z v u)) ≤
    2*sz (G.mid u v z)*sz (G.W u z \ G.S v) - 4 := by
  have h1 := h.ok.side_cost e z
  have h2 := h.ok.side_cost f u
  rw [σ_comm] at h2
  have hd : (∑ x ∈ G.W u v \ G.S z, G.δ F x) +
      (∑ x ∈ G.W z v \ G.S u, G.δ F x) ≤ ∑ x ∈ G.S v, G.δ F x := by
    rw [← sum_union (by rw [disjoint_left]; unfold W; grind)]
    exact sum_le_sum_of_subset_of_nonneg (by unfold W; grind) fun x _ _ => h.ok.nn x
  have hn1 := sum_nonneg (s := G.side u v z) (fun x _ => sz_nn (N F x \ G.U u v))
  have hn2 := sum_nonneg (s := G.side z v u) (fun x _ => sz_nn (N F x \ G.U z v))
  linarith only [h1,h2,hd,hn1,hn2,h.boundary e f]

omit [Fintype V] in
lemma side_disj (G : Host V) (u v z : V) : Disjoint (G.side u v z) (G.side z v u) := by
  rw [disjoint_left]
  simp only [side_mem]
  grind

lemma cross_degree (G : Host V) (F : Edges V) (u v z x : V) :
    sz (G.side u v z) - 1 - G.cost F u v z x ≤ sz (N F x ∩ G.side z v u) := by
  have hs := sz_cover (show N F x ∩ G.good u v z ⊆
      (G.S u \ G.side u v z) ∪ (N F x ∩ G.side z v u) by unfold good; grind)
  rw [sz_diff (show G.side u v z ⊆ G.S u by unfold side W; grind), sz_S, M] at hs
  unfold cost
  linarith

lemma Valid.cost_bad (h : G.Valid F) (u v z x : V) :
    sz (G.S x \ G.good u v z) ≤ G.cost F u v z x + 1 := by
  have hs := sz_split (G.S x) (G.good u v z)
  rw [sz_S, M] at hs
  unfold cost
  linarith only [hs, sz_le (inter_subset_inter (h.ng x)
    (Subset.rfl : G.good u v z ⊆ _))]

end
end Diamond.Host

/-! The minimum side cost forces overlap. Here we use just 2t+1 ≤ d,
so the auxiliary parameter H can be smaller by one when the chord is absent. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

lemma min_charge {A B : Finset V} {p q : V → ℝ} {H j : ℝ}
    (hH : 0 ≤ H) (hj : 0 ≤ j)
    (ha : H+j+1 ≤ sz A) (hb : H+j+1 ≤ sz B) (x : V)
    (hr : 0 ≤ p x) (hp : ∀ a ∈ A, p x ≤ p a) (hq : ∀ b ∈ B, p x ≤ q b)
    {T : Finset V} (ht : T ⊆ B) (hd : sz A-1-p x ≤ sz T)
    (hy : ∀ b ∈ T, H ≤ p x + q b) :
    7*H^2/8+j*H ≤ (∑ a ∈ A, p a) + (∑ b ∈ B, q b) := by
  have h1 := sum_lower hp
  have h2 := sum_lower hq
  have h3 := mul_le_mul_of_nonneg_right ha hr
  have h4 := mul_le_mul_of_nonneg_right hb hr
  rcases le_total H (2*p x) with h|h
  · linarith only [h1,h2,h3,h4,sq_nonneg H,
      mul_le_mul_of_nonneg_left h (show 0 ≤ H+j+1 by positivity), hH]
  · have he := lower_extra (k := H-2*p x) ht hq (fun b hbt => by linarith only [hy b hbt])
    have h5 := mul_le_mul_of_nonneg_right (show H+j-p x ≤ sz T by linarith)
      (sub_nonneg.mpr h)
    linarith only [he,h5,h1,h3,h4,sq_nonneg (p x-H/4),hr]

namespace Host
variable {G : Host V} {F : Edges V} {u v z x y : V}

lemma cross_cover (hx : x ∈ G.side u v z) (hy : y ∈ G.side z v u) :
    G.W x y ⊆ ((G.W u z).erase u).erase z ∪
      ((G.S x \ G.good u v z) ∪ (G.S y \ G.good z v u)) := by
  have h1 : z ∉ G.S x := fun h => (side_mem.mp hx).2.2 ((G.sym x z).mp h)
  have h2 : u ∉ G.S y := fun h => (side_mem.mp hy).2.2 ((G.sym y u).mp h)
  unfold W good side W
  grind

lemma erase_ends (G : Host V) (ne : u ≠ z) :
    sz (((G.W u z).erase u).erase z) ≤ sz (G.W u z) - 2 + 2*G.σ u z := by
  by_cases hu : u ∈ G.S z
  · have h1 : u ∈ G.W u z := mem_inter.mpr ⟨G.self u,hu⟩
    have h2 : z ∈ (G.W u z).erase u :=
      mem_erase.mpr ⟨ne.symm,mem_inter.mpr ⟨(G.sym z u).mp hu,G.self z⟩⟩
    rw [σ, ite_eq_left hu]
    linarith only [sz_erase h1, sz_erase h2]
  · rw [σ, ite_eq_right hu]
    linarith only [sz_le ((erase_subset z ((G.W u z).erase u)).trans (erase_subset u _))]

variable [Fintype V]

lemma Core.cross_cost (h : G.Core F) (ne : u ≠ z) (hx : x ∈ G.side u v z)
    (hy : y ∈ G.side z v u) (he : s(x,y) ∈ F) :
    G.M/2 - sz (G.W u z) - G.σ u z ≤ G.cost F u v z x + G.cost F z v u y := by
  have hs := sz_cover (cross_cover hx hy)
  rw [G.sz_W x y] at hs
  have ht := h.t_int he
  have hm : G.M = G.d+1 := rfl
  have hσ : G.σ u z ≤ 1 := by unfold σ; split <;> norm_num
  linarith only [hσ, hs, ht, hm, G.erase_ends ne, h.ok.cost_bad u v z x,
    h.ok.cost_bad z v u y, sz_union_le (G.S x \ G.good u v z) (G.S y \ G.good z v u)]

lemma Core.side_size (h : G.Core F) (e : s(u,v) ∈ F) (z : V) :
    G.M/2 - sz (G.W u z) - G.σ u z + sz (G.W u z \ G.S v) + 1 ≤
    sz (G.side u v z) := by
  have hh : sz (G.W u v \ G.S z) = sz (G.side u v z) + G.σ u z := by
    by_cases hu : u ∈ G.S z
    · have hn : u ∉ G.W u v \ G.S z := by simp [hu]
      rw [side, erase_eq_of_notMem hn, σ, ite_eq_left hu, add_zero]
    · rw [side, σ, ite_eq_right hu, sz_erase (mem_sdiff.mpr ⟨h.ok.first e, hu⟩)]
  have hi := sz_split (G.W u v) (G.S z)
  rw [hh, G.sz_W u v] at hi
  have hm := G.mid_total u v z
  unfold mid at hm
  linarith only [hi, hm, h.t_int e, show G.M = G.d + 1 from rfl]

lemma Core.min_side (h : G.Core F) (e : s(u,v) ∈ F) (f : s(z,v) ∈ F)
    (ne : u ≠ z) {H : ℝ} (hH : H = G.M/2 - sz (G.W u z) - G.σ u z) (h0 : 0 ≤ H)
    (hx : x ∈ G.side u v z) (hp : ∀ a ∈ G.side u v z, G.cost F u v z x ≤ G.cost F u v z a)
    (hq : ∀ b ∈ G.side z v u, G.cost F u v z x ≤ G.cost F z v u b) :
    7*H^2/8 + sz (G.W u z \ G.S v)*H ≤
      (∑ a ∈ G.side u v z, G.cost F u v z a) + (∑ b ∈ G.side z v u, G.cost F z v u b) := by
  have h1 := h.side_size e z
  have h2 := h.side_size f u
  rw [G.W_comm z u, G.σ_comm z u] at h2
  rw [← hH] at h1 h2
  refine min_charge h0 (sz_nn _) h1 h2 x (h.ok.cost_nn _ _ _ _) hp hq
    inter_subset_right (G.cross_degree F u v z x) ?_
  intro b hb
  rw [hH]
  exact h.cross_cost ne hx (mem_inter.mp hb).2 (mem_N.mp (mem_inter.mp hb).1)

lemma Core.side_lower (h : G.Core F) (e : s(u,v) ∈ F) (f : s(z,v) ∈ F)
    (ne : u ≠ z) {H : ℝ} (hH : H = G.M/2 - sz (G.W u z) - G.σ u z) (h0 : 0 ≤ H) :
    7*H^2/8 + sz (G.W u z \ G.S v)*H ≤
      (∑ a ∈ G.side u v z, G.cost F u v z a) + (∑ b ∈ G.side z v u, G.cost F z v u b) := by
  have h1 := h.side_size e z
  have h2 := h.side_size f u
  rw [G.W_comm z u, G.σ_comm z u] at h2
  have h3 := sz_nn (G.W u z \ G.S v)
  have hx : (G.side u v z).Nonempty := by
    by_contra! ht
    rw [ht, sz_empty] at h1
    linarith
  have hy : (G.side z v u).Nonempty := by
    by_contra! ht
    rw [ht, sz_empty] at h2
    linarith
  obtain ⟨a,ha,hp⟩ := exists_min_image _ (G.cost F u v z) hx
  obtain ⟨b,hb,hq⟩ := exists_min_image _ (G.cost F z v u) hy
  rcases le_total (G.cost F u v z a) (G.cost F z v u b) with hc|hc
  · exact h.min_side e f ne hH h0 ha hp (fun b' hb' => hc.trans (hq b' hb'))
  · have hm : H = G.M/2 - sz (G.W z u) - G.σ z u := by rw [W_comm, σ_comm]; exact hH
    rw [add_comm (∑ a ∈ _, _), W_comm]
    exact h.min_side f e ne.symm hm h0 hb hq (fun a' ha' => hc.trans (hp a' ha'))

lemma side_impossible (M c q j H σ m n : ℝ) (hM : 0 < M) (hj : 0 ≤ j)
    (hs : σ = 0 ∨ σ = 1) (hc : c = q+j) (bad : c ≤ 161/500*M)
    (hH : H = M/2-c-σ) (hm : H+j+1 ≤ m) (hn : H+j+1 ≤ n)
    (h : 7*H^2/8+j*H + 2*σ*(m+n) ≤ 2*q*j-4) : False := by
  have h0 : 7*(M/2-c)^2/8+j*(M/2-c) ≤ 2*c*j-2*j^2 := by
    subst H c
    rcases hs with hs|hs <;> subst σ <;> linarith
  have hp : 0 < M/2-c := by linarith
  have hx : 0 < 2*c-(M/2-c) := by
    by_contra! ht
    linarith only [h0, sq_pos_of_pos hp, sq_nonneg j,
      mul_nonpos_of_nonpos_of_nonneg ht hj]
  have h1 : (2*c-(M/2-c))^2 ≤ (233/500*M)^2 :=
    pow_le_pow_left₀ hx.le (by linarith) _
  have h2 : (89/500*M)^2 ≤ (M/2-c)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith only [h1,h2,h0,sq_pos_of_pos hM, sq_nonneg (4*j-(2*c-(M/2-c)))]

/-- Uniform two-step overlap, without any assumption on the chord. -/
theorem Core.two (h : G.Core F) (e : s(u,v) ∈ F) (f : s(z,v) ∈ F) :
    161/500 * G.M ≤ sz (G.W u z) := by
  by_contra! bad
  have ne : u ≠ z := by
    rintro rfl
    rw [W, inter_self, sz_S] at bad
    linarith only [bad,G.M_pos]
  let H := G.M/2 - sz (G.W u z) - G.σ u z
  have hs : G.σ u z = 0 ∨ G.σ u z = 1 := by unfold σ; split <;> simp
  have ht : 0 ≤ H := by
    have hw := h.two_sq e f h.ok.nn
    have hc := sz_nn (G.W u z)
    have hc2 : 2 < sz (G.W u z) := by nlinarith
    dsimp [H]
    rcases hs with hs|hs <;> linarith
  have h1 := h.side_size e z
  have h2 := h.side_size f u
  rw [G.W_comm z u, G.σ_comm z u] at h2
  exact side_impossible _ _ _ _ H _ _ _ G.M_pos (sz_nn _) hs (G.mid_total u v z).symm bad.le
    rfl h1 h2 (by linarith only [h.side_lower e f ne (show H = _ from rfl) ht, h.side_total e f])

end Host
end
end Diamond

/-! Turning a selected three-edge path into the edge table of Section 3. -/
namespace Diamond.Path
open Finset
open scoped Classical
noncomputable section

def code (a b c d : Bool) : I :=
  ⟨(15 + a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat) % 16, Nat.mod_lt _ (by decide)⟩

def bit (b : Bool) : ℤ := if b then 1 else 0
def seen (a b x y : Bool) := (a && b && (x || y)) || (x && y && (a || b))

lemma bits : ∀ a b c d, let i := code a b c d
    mem 1 i = bit a ∧ mem 2 i = bit b ∧ mem 4 i = bit c ∧ mem 8 i = bit d ∧
    mem 5 i = bit (a && c) ∧ mem 10 i = bit (b && d) ∧ mem 9 i = bit (a && d) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma hit_bits : ∀ a b c d e f g h, let i := code a b c d; let j := code e f g h
    hits 0 i j = bit (seen a b e f) ∧ hits 1 i j = bit (seen b c f g) ∧
    hits 2 i j = bit (seen c d g h) := by decide +kernel

lemma zero_hits : ∀ k : Fin 3, ∀ i, hits k.val i 15 = 0 ∧ hits k.val 15 i = 0 := by
  decide +kernel

variable {V : Type*} [Fintype V]

def part (m : V → I) (i : I) := univ.filter fun x => m x = i ∧ i ≠ 15
def counts (m : V → I) (i : I) := sz (part m i) + if i = 15 then 1 else 0
def table (F : Edges V) (m : V → I) (i j : I) := links (N F) (part m i) (part m j)

lemma count_le (m : V → I) (i : I) : sz (part m i) ≤ counts m i := by
  unfold counts
  split <;> linarith

lemma count_nn (m : V → I) (i : I) : 0 ≤ counts m i := (sz_nn _).trans (count_le m i)

lemma classes (m : V → I) (f : I → V → ℝ) :
    (∑ i, ∑ x ∈ part m i, f i x) = ∑ x, if m x ≠ 15 then f (m x) x else 0 := by
  simp only [part, sum_filter, ite_and]
  rw [sum_comm]
  simp

lemma mem_sum (m : V → I) (s : ℕ) (hs : mem s 15 = 0) (A : Finset V)
    (h : ∀ x, mem s (m x) = if x ∈ A then 1 else 0) :
    lin (counts m) (mem s) = sz A := by
  have he : lin (counts m) (mem s) = ∑ i, ∑ _ ∈ part m i, (mem s i : ℝ) := by
    refine sum_congr rfl fun i _ => ?_
    rw [sz_sum_const, counts]
    by_cases hi : i = 15
    · simp [hi, hs]
    · simp [hi, mul_comm]
  rw [he, classes m (fun i _ => (mem s i : ℝ))]
  conv_rhs => rw [← univ_inter A, inter_comm, sz_hit]
  refine sum_congr rfl fun x _ => ?_
  have hx := h x
  by_cases hi : m x = 15
  · rw [hi, hs] at hx
    have ha : x ∉ A := by intro ha; simp [ha] at hx
    simp [hi,ha]
  · simp [hi,hx]

variable {G : Host V} {F : Edges V}

lemma table_cap (h : G.Valid F) (m : V → I) (i j : I) :
    table F m i j ≤ counts m i * (counts m j - if i=j then 1 else 0) := by
  unfold table
  by_cases he : i = j
  · subst j
    by_cases hi : i = 15
    · simp [hi, counts, part, links]
    · simpa [counts, hi] using h.offdiag (part m i)
  · rw [ite_eq_right he, sub_zero]
    exact (links_le _ _ _).trans (mul_le_mul (count_le m i) (count_le m j)
      (sz_nn _) (count_nn m i))

lemma table_row (m : V → I) (i : I) {μ : ℝ} (hle : μ ≤ G.d) (hμ : ∀ x, μ ≤ G.δ F x) :
    ∑ j, table F m i j ≤ (G.d-μ)*counts m i := by
  have h1 : ∀ x, ∑ j, sz (N F x ∩ part m j) ≤ G.d-μ := by
    intro x
    simp only [sz_hit]
    rw [classes m (fun _ y => if y ∈ N F x then 1 else 0)]
    have he : (∑ y, if m y ≠ 15 then if y ∈ N F x then (1:ℝ) else 0 else 0) ≤
        sz (N F x ∩ univ) := by
      rw [sz_hit]
      exact sum_le_sum fun y _ => by split_ifs <;> norm_num
    rw [inter_univ] at he
    have hx := hμ x
    unfold Host.δ at hx
    linarith
  unfold table links
  rw [sum_comm, mul_comm]
  exact (sum_upper (fun x _ => h1 x)).trans
    (mul_le_mul_of_nonneg_right (count_le m i) (sub_nonneg.mpr hle))

lemma table_pair (F : Edges V) (m : V → I) (k : Fin 3) :
    pair (table F m) (hits k.val) = ∑ p ∈ arcs F, (hits k.val (m p.1) (m p.2) : ℝ) := by
  rw [sum_arcs F (fun x y => (hits k.val (m x) (m y) : ℝ))]
  let f (i j : I) (x y : V) : ℝ :=
    (hits k.val i j : ℝ) * (if y ∈ N F x then 1 else 0)
  have h1 (i : I) (x : V) : (∑ j, ∑ y ∈ part m j, f i j x y) =
      ∑ y ∈ N F x, (hits k.val i (m y) : ℝ) := by
    rw [classes m (fun j y => f i j x y)]
    conv_rhs => rw [← univ_inter (N F x), ← sum_ite_mem]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : m y = 15
    · simp [hy, (zero_hits k i).1]
    · simp [f,hy]
  have h2 : pair (table F m) (hits k.val) =
      ∑ i, ∑ x ∈ part m i, ∑ y ∈ N F x, (hits k.val i (m y) : ℝ) := by
    unfold pair table
    simp only [links_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => h1 i x
  rw [h2, classes m (fun i x => ∑ y ∈ N F x, (hits k.val i (m y) : ℝ))]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : m x = 15
  · simp [hx, (zero_hits k _).2]
  · simp [hx]

end
end Diamond.Path

/-! The end-star overlap for every length-three selected walk. -/
namespace Diamond.Host
open Finset _root_.Diamond.Path
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {a b c d : V}

def mask (G : Host V) (a b c d x : V) :=
  code (decide (x ∈ G.S a)) (decide (x ∈ G.S b)) (decide (x ∈ G.S c)) (decide (x ∈ G.S d))

lemma Core.hit_count (h : G.Core F) (e : s(a,b) ∈ F)
    (m : V → I) (k : Fin 3) (he : ∀ x y, hits k.val (m x) (m y) =
      bit (seen (decide (x ∈ G.S a)) (decide (x ∈ G.S b))
        (decide (y ∈ G.S a)) (decide (y ∈ G.S b)))) :
    G.M*G.d + 2 ≤ pair (table F m) (hits k.val) := by
  have h1 : pair (table F m) (hits k.val) = 2 * G.h F a b := by
    rw [table_pair, h.ok.count]
    refine sum_congr rfl fun p _ => ?_
    simp [he, bit, seen, G.sees_iff, W, U]
  linarith only [h1, h.high e, G.two_K]

set_option maxHeartbeats 500000 in
theorem Core.three (h : G.Core F) (e : s(a,b) ∈ F) (f : s(b,c) ∈ F)
    (g : s(c,d) ∈ F) {μ : ℝ} (hμ : ∀ x, μ ≤ G.δ F x) (hn : 0 ≤ μ) :
    G.M/4 + μ < sz (G.W a d) := by
  let m := G.mask a b c d
  have hb (x : V) := bits (decide (x ∈ G.S a)) (decide (x ∈ G.S b))
      (decide (x ∈ G.S c)) (decide (x ∈ G.S d))
  have hh (x y : V) := hit_bits (decide (x ∈ G.S a)) (decide (x ∈ G.S b))
      (decide (x ∈ G.S c)) (decide (x ∈ G.S d)) (decide (y ∈ G.S a))
      (decide (y ∈ G.S b)) (decide (y ∈ G.S c)) (decide (y ∈ G.S d))
  have ha := mem_sum m 1 (by decide +kernel) (G.S a)
    (fun x => by simpa only [m,mask,bit, decide_eq_true_eq] using (hb x).1)
  have hb' := mem_sum m 2 (by decide +kernel) (G.S b)
    (fun x => by simpa only [m,mask,bit, decide_eq_true_eq] using (hb x).2.1)
  have hc := mem_sum m 4 (by decide +kernel) (G.S c)
    (fun x => by simpa only [m,mask,bit, decide_eq_true_eq] using (hb x).2.2.1)
  have hd := mem_sum m 8 (by decide +kernel) (G.S d)
    (fun x => by simpa only [m,mask,bit, decide_eq_true_eq] using (hb x).2.2.2.1)
  simp only [sz_S] at ha hb' hc hd
  have hac := mem_sum m 5 (by decide +kernel) (G.W a c) (fun x => by
    simpa only [m,mask,bit, Bool.and_eq_true, decide_eq_true_eq, W, mem_inter] using (hb x).2.2.2.2.1)
  have hbd := mem_sum m 10 (by decide +kernel) (G.W b d) (fun x => by
    simpa only [m,mask,bit, Bool.and_eq_true, decide_eq_true_eq, W, mem_inter] using (hb x).2.2.2.2.2.1)
  have had := mem_sum m 9 (by decide +kernel) (G.W a d) (fun x => by
    simpa only [m,mask,bit, Bool.and_eq_true, decide_eq_true_eq, W, mem_inter] using (hb x).2.2.2.2.2.2)
  have hle : μ ≤ G.d := (hμ a).trans (sub_le_self _ (sz_nn _))
  rw [← had]
  exact three_steps (counts m) (table F m) G.M G.d μ (count_nn m) (by simp [counts,part])
    (by rw [M]; ring) ha hb' hc hd (by rw [hac]; exact h.two e (flip f))
    (by rw [hbd]; exact h.two f (flip g)) (fun _ _ => links_nn _ _ _)
    (fun _ _ => (N_sym F).comm _ _) (table_cap h.ok m) (fun i => table_row m i hle hμ) hn
    (h.hit_count e m 0 fun x y => (hh x y).1)
    (h.hit_count f m 1 fun x y => (hh x y).2.1)
    (h.hit_count g m 2 fun x y => (hh x y).2.2)

end
end Diamond.Host

/-! Components of the selected edges, including propagation from any vertex
of the component. The host may have links between different components. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u v x y : V}

def comp (F : Edges V) (u : V) : Finset V :=
  univ.filter fun x => ∀ P : V → Prop, P u → (∀ a b, s(a,b) ∈ F → P a → P b) → P x

lemma root_mem (F : Edges V) (u : V) : u ∈ comp F u :=
  mem_filter.mpr ⟨mem_univ _,fun _ hu _ => hu⟩

lemma propagate {P : V → Prop} (hx : x ∈ comp F u)
    (hr : P u) (ht : ∀ a b, s(a,b) ∈ F → P a → P b) : P x :=
  (mem_filter.mp hx).2 P hr ht

lemma adj_mem (e : s(x,y) ∈ F) (hx : x ∈ comp F u) : y ∈ comp F u :=
  mem_filter.mpr ⟨mem_univ _,fun _ hu ht => ht x y e (propagate hx hu ht)⟩

lemma propagate_from {P : V → Prop} (hx : x ∈ comp F u) (hy : y ∈ comp F u)
    (hr : P x) (ht : ∀ a b, s(a,b) ∈ F → P a → P b) : P y := by
  refine propagate hy ?_ ht
  by_contra h
  exact (propagate (P := fun z => ¬P z) hx h fun a b e ha hb => ha (ht b a (flip e) hb)) hr

lemma mem_of_adj (e : s(x,y) ∈ F) : x ∈ comp F u ↔ y ∈ comp F u :=
  ⟨adj_mem e,adj_mem (flip e)⟩

def block (F : Edges V) (u : V) : Edges V := F.filter fun e => ∀ v ∈ e, v ∈ comp F u

lemma block_sub (F : Edges V) (u : V) : block F u ⊆ F := filter_subset _ _

@[simp] lemma mem_block : s(x,y) ∈ block F u ↔ s(x,y) ∈ F ∧ x ∈ comp F u := by
  simp only [block, mem_filter, Sym2.mem_iff]
  exact ⟨fun h => ⟨h.1,h.2 _ (Or.inl rfl)⟩,fun h =>
    ⟨h.1,fun z hz => by rcases hz with rfl|rfl; exact h.2; exact adj_mem h.1 h.2⟩⟩

lemma supp_block (F : Edges V) (u : V) : supp (block F u) ⊆ comp F u := by
  intro x hx
  obtain ⟨y,hy⟩ := mem_supp.mp hx
  exact (mem_block.mp hy).2

lemma N_block (hx : x ∈ comp F u) : N (block F u) x = N F x := by
  ext
  simp [hx]

lemma N_comp (hx : x ∈ comp F u) : N F x ⊆ comp F u :=
  fun _ hy => adj_mem (mem_N.mp hy) hx

lemma comp_cut (F : Edges V) (u : V) : links (N F) (comp F u) (comp F u)ᶜ = 0 :=
  links_zero (fun _ hx _ hy h => mem_compl.mp hy (N_comp hx h))

lemma Host.Valid.hand_block (h : G.Valid F) (u : V) :
    (∑ x ∈ comp F u, sz (N F x)) = 2*sz (block F u) := by
  rw [← (h.sub (block_sub F u)).hand_on (supp_block F u)]
  exact sum_congr rfl fun x hx => by rw [N_block hx]

namespace Host
/-- Minimum deficit at a nonisolated root. -/
structure Root (G : Host V) (F : Edges V) (u : V) : Prop extends G.Core F where
  least : ∀ x, G.δ F u ≤ G.δ F x
  edge : ∃ v, s(u,v) ∈ F

lemma Core.exists_root (h : G.Core F) (hne : F.Nonempty) : ∃ u, G.Root F u := by
  obtain ⟨e,he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨u,_,hu⟩ := exists_min_image (univ : Finset V) (G.δ F) ⟨a,mem_univ a⟩
    have hm := hu a (mem_univ _)
    have hn := one_le_sz (mem_N.mpr he)
    unfold δ at hm
    have hs : (N F u).Nonempty := by
      by_contra! ht
      rw [ht,sz_empty] at hm
      linarith
    obtain ⟨v,hv⟩ := hs
    exact ⟨u,h,fun x => hu x (mem_univ _),v,mem_N.mp hv⟩

lemma Root.mu (h : G.Root F u) : G.δ F u ≤ 43/250*G.d := by
  obtain ⟨v,e⟩ := h.edge
  exact (h.toCore.constants e h.least (h.ok.nn u)).1

lemma Root.four (h : G.Root F u) : 4 ≤ G.d := by
  obtain ⟨v,e⟩ := h.edge
  exact h.toCore.degree e

lemma Root.pos (h : G.Root F u) : 0 < G.d := by linarith only [h.four]

end Host
end
end Diamond

/-! The first three layers and the constraints on their closed stars. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def ball (F : Edges V) (u : V) := insert u (N F u)
def second (F : Edges V) (u : V) :=
  univ.filter fun z => z ∉ ball F u ∧ ∃ v, s(u,v) ∈ F ∧ s(v,z) ∈ F
def near (F : Edges V) (u : V) := ball F u ∪ second F u
def third (F : Edges V) (u : V) :=
  univ.filter fun z => z ∉ near F u ∧ ∃ v ∈ second F u, s(v,z) ∈ F
def rest (F : Edges V) (u : V) := (near F u ∪ third F u)ᶜ

variable {F : Edges V} {G : Host V} {u v y z : V}

@[simp] lemma mem_ball : z ∈ ball F u ↔ z = u ∨ s(u,z) ∈ F := by simp [ball]
@[simp] lemma mem_second : z ∈ second F u ↔
    z ∉ ball F u ∧ ∃ v, s(u,v) ∈ F ∧ s(v,z) ∈ F := by simp [second]
lemma ball_near (F : Edges V) (u : V) : ball F u ⊆ near F u := subset_union_left
lemma second_near (F : Edges V) (u : V) : second F u ⊆ near F u := subset_union_right
@[simp] lemma mem_third : z ∈ third F u ↔
    z ∉ near F u ∧ ∃ v ∈ second F u, s(v,z) ∈ F := by simp [third]
@[simp] lemma mem_rest : z ∈ rest F u ↔ z ∉ near F u ∧ z ∉ third F u := by simp [rest]

lemma near_disj (F : Edges V) (u : V) : Disjoint (ball F u) (second F u) :=
  disjoint_left.mpr fun _ h1 h2 => (mem_second.mp h2).1 h1
lemma third_disj (F : Edges V) (u : V) : Disjoint (near F u) (third F u) :=
  disjoint_left.mpr fun _ h1 h2 => (mem_third.mp h2).1 h1
lemma rest_disj (F : Edges V) (u : V) : Disjoint (near F u ∪ third F u) (rest F u) :=
  disjoint_left.mpr fun _ h1 h2 => mem_compl.mp h2 h1

lemma ball_comp (F : Edges V) (u : V) : ball F u ⊆ comp F u := by
  intro z hz
  rcases mem_ball.mp hz with rfl|he
  · exact root_mem _ _
  · exact adj_mem he (root_mem _ _)
lemma second_comp (F : Edges V) (u : V) : second F u ⊆ comp F u := by
  intro z hz
  obtain ⟨v,e,f⟩ := (mem_second.mp hz).2
  exact adj_mem f (adj_mem e (root_mem _ _))
lemma near_comp (F : Edges V) (u : V) : near F u ⊆ comp F u :=
  union_subset (ball_comp F u) (second_comp F u)
lemma third_comp (F : Edges V) (u : V) : third F u ⊆ comp F u := by
  intro z hz
  obtain ⟨v,hv,e⟩ := (mem_third.mp hz).2
  exact adj_mem e (second_comp F u hv)

lemma ball_adj (hv : v ∈ ball F u) (e : s(v,y) ∈ F) : y ∈ near F u := by
  by_cases hy : y ∈ ball F u
  · exact ball_near _ _ hy
  rcases mem_ball.mp hv with rfl|he
  · exact ball_near _ _ (mem_ball.mpr (Or.inr e))
  · exact second_near _ _ (mem_second.mpr ⟨hy,v,he,e⟩)

lemma near_adj (hv : v ∈ near F u) (e : s(v,y) ∈ F) : y ∉ rest F u := by
  intro hy
  obtain ⟨h1,h2⟩ := mem_rest.mp hy
  rcases mem_union.mp hv with h|h
  · exact h1 (ball_adj h e)
  · exact h2 (mem_third.mpr ⟨h1,v,h,e⟩)

lemma near_miss (hy : y ∉ near F u) : N F y ∩ ball F u = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  exact hy (ball_adj (mem_inter.mp hv).2 (flip (mem_N.mp (mem_inter.mp hv).1)))

lemma rest_miss (hy : y ∈ rest F u) : N F y ∩ near F u = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  exact near_adj (mem_inter.mp hv).2 (flip (mem_N.mp (mem_inter.mp hv).1)) hy

namespace Host

def overlap (G : Host V) (F : Edges V) (u z : V) := sz (G.S z ∩ ball F u)

lemma Valid.ball_sub (h : G.Valid F) (u : V) : ball F u ⊆ G.S u :=
  insert_subset (G.self _) (h.ng _)

lemma Valid.sz_ball (h : G.Valid F) (u : V) : sz (ball F u) = G.M - G.δ F u := by
  rw [ball, sz_insert (h.no _), M, δ]
  ring

lemma Valid.overlap_le (h : G.Valid F) (u z : V) :
    sz (G.W u z) ≤ G.overlap F u z + G.δ F u := by
  rw [← h.missing, overlap]
  apply sz_cover
  unfold W ball
  grind

lemma Valid.link_loss (h : G.Valid F) (hy : y ∉ near F u) :
    G.overlap F u y ≤ G.δ F y := by
  have hm := h.miss (A := ball F u) y (fun he => hy (ball_near _ _ he))
  rwa [near_miss hy, sz_empty, add_zero] at hm

lemma Root.two_bounds (h : G.Root F u) (hz : z ∈ second F u) :
    161/500*G.M ≤ G.overlap F u z + G.δ F u ∧
    4*(G.M*G.δ F u+2) ≤ (G.overlap F u z + G.δ F u)^2 := by
  obtain ⟨v,e,f⟩ := (mem_second.mp hz).2
  have hs := h.ok.overlap_le u z
  exact ⟨(h.toCore.two e (flip f)).trans hs,
    (h.toCore.two_sq e (flip f) h.least).trans (pow_le_pow_left₀ (sz_nn _) hs _)⟩

lemma Root.two_overlap (h : G.Root F u) (hz : z ∈ second F u) :
    59/200*G.M ≤ G.overlap F u z := by
  have hm := G.M_pos
  have hf := h.mu
  rw [show G.d = G.M-1 by rw [M]; ring] at hf
  have hn := h.ok.nn u
  obtain ⟨h1,h2⟩ := h.two_bounds hz
  by_contra! bad
  have h3 : 27/1000*G.M ≤ G.δ F u := by linarith
  have h4 := pow_le_pow_left₀ (add_nonneg (show 0 ≤ G.overlap F u z from sz_nn _) hn)
    (add_le_add_left bad.le (G.δ F u)) 2
  linarith only [h2,h4,
    mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ G.M-G.δ F u by linarith),
    mul_le_mul_of_nonneg_right h3 hm.le, sq_nonneg G.M]

lemma Root.three_overlap (h : G.Root F u) (hy : y ∈ third F u) :
    G.M/4 < G.overlap F u y := by
  obtain ⟨z,hz,g⟩ := (mem_third.mp hy).2
  obtain ⟨v,e,f⟩ := (mem_second.mp hz).2
  linarith only [h.toCore.three e f g h.least (h.ok.nn u), h.ok.overlap_le u y]

lemma Root.three_loss (h : G.Root F u) (hy : y ∈ third F u) :
    G.M/4 ≤ G.δ F y :=
  (h.three_overlap hy).le.trans (h.ok.link_loss (mem_third.mp hy).1)

end Host
end
end Diamond

/-! Summing the four pointwise charges in (11). -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def wt (F : Edges V) (u : V) (T : Finset V) :=
  sz (T ∩ near F u) + sz (T ∩ third F u)/2

lemma wt_eq (F : Edges V) (u : V) (T : Finset V) :
    wt F u T = sz (T ∩ ball F u) + sz (T ∩ second F u) + sz (T ∩ third F u)/2 := by
  unfold wt near
  rw [inter_union_distrib_left, sz_union]
  exact (near_disj F u).mono inter_subset_right inter_subset_right

lemma wt_split (F : Edges V) (u : V) (T B : Finset V) :
    wt F u T = wt F u (T ∩ B) + wt F u (T \ B) := by
  have h (C : Finset V) : sz (T ∩ C) = sz (T ∩ B ∩ C) + sz ((T \ B) ∩ C) := by
    rw [← sz_union (by rw [disjoint_left]; grind)]
    congr 1
    ext
    grind
  unfold wt
  linarith only [h (near F u),h (third F u)]

lemma layer_sum (F : Edges V) (u : V) (T : Finset V) (f : V → ℝ) :
    (∑ x ∈ T, f x) = (∑ x ∈ T ∩ ball F u, f x) + (∑ x ∈ T ∩ second F u, f x) +
      (∑ x ∈ T ∩ third F u, f x) + (∑ x ∈ T ∩ rest F u, f x) := by
  rw [← sum_union ((near_disj F u).mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, ← near, ← sum_union ((third_disj F u).mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, ← sum_union ((rest_disj F u).mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left]
  congr 1
  ext
  simp only [mem_inter, mem_union, mem_rest]
  tauto

lemma layer_sz (F : Edges V) (u : V) (T : Finset V) :
    sz (T ∩ ball F u) + sz (T ∩ second F u) + sz (T ∩ third F u) + sz (T ∩ rest F u)
      = sz T := by
  simpa [sz] using (layer_sum F u T (fun _ => 1)).symm

namespace Host
variable {G : Host V} {F : Edges V} {u v w x : V}

def charge (G : Host V) (F : Edges V) (v w x : V) :=
  G.slots F v w x + (sz (G.P v w) - sz (N F x ∩ G.P v w))

lemma total_charge (G : Host V) (F : Edges V) (v w : V) :
    (∑ x ∈ G.W v w, G.charge F v w x) = G.loss F v w := by
  simp only [charge, loss, misses, links, sum_add_distrib, sum_sub_distrib, sz_sum_const]

lemma charge_le {B : Finset V} (F : Edges V) (v w x : V) (hb : B ⊆ G.P v w)
    (hn : ∀ y ∈ B, y ∉ N F x) :
    G.slots F v w x + sz B ≤ G.charge F v w x := by
  have h1 : Disjoint B (N F x ∩ G.P v w) :=
    disjoint_left.mpr fun _ h k => hn _ h (mem_inter.mp k).1
  have h2 := sz_le (union_subset hb (inter_subset_right (s₁ := N F x)))
  rw [sz_union h1] at h2
  unfold charge
  linarith

lemma Valid.slot_bound (h : G.Valid F) (hx : x ∈ G.W v w) (B : Finset V) :
    sz (G.S x ∩ B) ≤ sz (G.U v w ∩ B) + G.slots F v w x := by
  let T := insert x (N F x ∩ G.U v w)
  have ht : T ⊆ G.S x := insert_subset (G.self x) (inter_subset_left.trans (h.ng _))
  have htu : T ⊆ G.U v w := insert_subset (G.W_sub _ _ hx) inter_subset_right
  have he : sz (G.S x \ T) = G.slots F v w x := by
    rw [sz_diff ht,sz_S,M]
    dsimp [T,Host.slots]
    rw [sz_insert (by simp [h.no x])]
    ring
  rw [← he]
  exact sz_cover (by grind)

lemma Valid.ball_charge (h : G.Valid F) (v w : V) (hx : x ∈ ball F u) :
    sz (G.P v w ∩ third F u) + sz (G.P v w ∩ rest F u) ≤ G.charge F v w x := by
  let T := (G.P v w ∩ third F u) ∪ (G.P v w ∩ rest F u)
  have hb : T ⊆ G.P v w := union_subset inter_subset_left inter_subset_left
  have hn : ∀ y ∈ T, y ∉ N F x := by
    intro y hy he
    have hz := ball_adj hx (mem_N.mp he)
    rcases mem_union.mp hy with h1|h2
    · exact (mem_third.mp (mem_inter.mp h1).2).1 hz
    · exact (mem_rest.mp (mem_inter.mp h2).2).1 hz
  have hs := charge_le F v w x hb hn
  dsimp [T] at hs
  rw [sz_union ((rest_disj F u).mono (inter_subset_right.trans subset_union_right)
    inter_subset_right)] at hs
  linarith only [hs,h.slot_nn v w x]

lemma Root.second_charge (h : G.Root F u) (hw : x ∈ G.W v w) (hx : x ∈ second F u) :
    59/200*G.M - sz (G.U v w ∩ ball F u) + sz (G.P v w ∩ rest F u) ≤
    G.charge F v w x := by
  have hn : ∀ y ∈ G.P v w ∩ rest F u, y ∉ N F x :=
    fun _ hy he => near_adj (second_near _ _ hx) (mem_N.mp he) (mem_inter.mp hy).2
  have hs := h.two_overlap hx
  unfold overlap at hs
  linarith only [hs,h.ok.slot_bound hw (ball F u),charge_le F v w x inter_subset_left hn]

lemma Root.third_charge (h : G.Root F u) (v w : V) (hx : x ∈ third F u) :
    G.M/4 + sz (G.P v w ∩ ball F u) ≤ G.charge F v w x := by
  have hn : ∀ y ∈ G.P v w ∩ ball F u, y ∉ N F x :=
    fun _ hy he => (mem_third.mp hx).1 (ball_adj (mem_inter.mp hy).2 (flip (mem_N.mp he)))
  linarith only [h.three_loss hx, G.slot_ge F v w x, charge_le F v w x inter_subset_left hn]

lemma Valid.rest_charge (h : G.Valid F) (hw : x ∈ G.W v w) (hx : x ∈ rest F u) :
    sz (G.U v w ∩ near F u) + sz (G.P v w ∩ near F u) - G.t v w ≤ G.charge F v w x := by
  have hn : ∀ y ∈ G.P v w ∩ near F u, y ∉ N F x :=
    fun _ hy he => near_adj (mem_inter.mp hy).2 (flip (mem_N.mp he)) hx
  have hs := charge_le F v w x inter_subset_left hn
  have sub : insert x (N F x ∩ G.U v w) ⊆ G.U v w \ near F u := by
    refine insert_subset (mem_sdiff.mpr ⟨G.W_sub _ _ hw,(mem_rest.mp hx).1⟩) ?_
    intro y hy
    obtain ⟨h1,h2⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨h2,fun h3 => near_adj h3 (flip (mem_N.mp h1)) hx⟩
  have he := sz_le sub
  rw [sz_insert (by simp [h.no x])] at he
  have ht := sz_split (G.U v w) (near F u)
  rw [sz_U, M] at ht
  unfold Host.slots at hs
  linarith only [hs,he,ht]

omit [Fintype V] in
lemma split_up (G : Host V) (v w : V) (B : Finset V) :
    sz (G.U v w ∩ B) = sz (G.W v w ∩ B) + sz (G.P v w ∩ B) := by
  rw [← sz_union (by rw [disjoint_left]; unfold P; grind)]
  have h := G.W_sub v w
  congr 1
  ext
  unfold P
  grind

lemma split_near (F : Edges V) (u : V) (B : Finset V) :
    sz (B ∩ near F u) = sz (B ∩ ball F u) + sz (B ∩ second F u) := by
  rw [near, inter_union_distrib_left]
  exact sz_union ((near_disj _ _).mono inter_subset_right inter_subset_right)

lemma Root.layer_cost (h : G.Root F u) (v w : V) :
    Cut.loss G.M (G.t v w)
      (sz (G.W v w ∩ ball F u)) (sz (G.W v w ∩ second F u))
      (sz (G.W v w ∩ third F u)) (sz (G.W v w ∩ rest F u))
      (sz (G.P v w ∩ ball F u)) (sz (G.P v w ∩ second F u))
      (sz (G.P v w ∩ third F u)) (sz (G.P v w ∩ rest F u)) ≤ G.loss F v w := by
  rw [← total_charge, layer_sum F u]
  have h1 := sum_lower (A := G.W v w ∩ ball F u) (f := G.charge F v w)
    (fun _ hx => h.ok.ball_charge v w (mem_inter.mp hx).2)
  have h2 := sum_lower (A := G.W v w ∩ second F u) (f := G.charge F v w)
    (fun _ hx => h.second_charge (mem_inter.mp hx).1 (mem_inter.mp hx).2)
  have h3 := sum_lower (A := G.W v w ∩ third F u) (f := G.charge F v w)
    (fun _ hx => h.third_charge v w (mem_inter.mp hx).2)
  have h4 := sum_lower (A := G.W v w ∩ rest F u) (f := G.charge F v w)
    (fun _ hx => h.ok.rest_charge (mem_inter.mp hx).1 (mem_inter.mp hx).2)
  rw [split_up] at h2
  rw [split_up, split_near, split_near] at h4
  unfold Cut.loss
  linarith only [h1,h2,h3,h4]

end Host
end
end Diamond

/-! The layer threshold propagates to the whole component, and vertices in
later layers can be paid for with links back to the first three layers. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u v w y : V}

omit [Fintype V] in
lemma private_parts (G : Host V) (v w : V) (A : Finset V) :
    sz (G.P v w ∩ A) = sz ((G.S v \ G.S w) ∩ A) + sz ((G.S w \ G.S v) ∩ A) := by
  rw [← sz_union (by rw [disjoint_left]; grind)]
  congr 1
  ext
  unfold P W U
  grind

lemma Root.wt_step (h : G.Root F u) (e : s(v,w) ∈ F)
    (hv : 3*G.M/5 < wt F u (G.S v)) : 3*G.M/5 < wt F u (G.S w) := by
  by_contra! hw
  let x : Cut.I → ℝ := fun i => match i.val with
    | 0 => sz (G.W v w ∩ ball F u)
    | 1 => sz (G.W v w ∩ second F u)
    | 2 => sz (G.W v w ∩ third F u)
    | 3 => sz (G.W v w ∩ rest F u)
    | 4 => sz ((G.S v \ G.S w) ∩ ball F u)
    | 5 => sz ((G.S v \ G.S w) ∩ second F u)
    | 6 => sz ((G.S v \ G.S w) ∩ third F u)
    | 7 => sz ((G.S v \ G.S w) ∩ rest F u)
    | 8 => sz ((G.S w \ G.S v) ∩ ball F u)
    | 9 => sz ((G.S w \ G.S v) ∩ second F u)
    | 10 => sz ((G.S w \ G.S v) ∩ third F u)
    | _ => sz ((G.S w \ G.S v) ∩ rest F u)
  have hx : ∀ i, 0 ≤ x i := by intro i; dsimp [x]; split <;> exact sz_nn _
  have h1 : x 0 + x 1 + x 2 + x 3 = G.M - G.t v w :=
    (layer_sz F u (G.W v w)).trans (G.sz_W v w)
  have h2 : x 4 + x 5 + x 6 + x 7 = G.t v w := layer_sz F u _
  have h3 : x 8 + x 9 + x 10 + x 11 = G.t v w :=
    (layer_sz F u (G.S w \ G.S v)).trans (G.t_comm w v)
  rw [wt_split F u (G.S v) (G.S w), wt_eq, wt_eq] at hv
  rw [wt_split F u (G.S w) (G.S v), inter_comm (G.S w), wt_eq, wt_eq] at hw
  have h4 := Cut.no_cross x G.M (G.t v w) G.M_pos hx h1 h2 h3 hv.le hw
  have h5 := (h.layer_cost v w).trans (h.toCore.relax e)
  simp only [private_parts] at h5
  exact (not_lt_of_ge h5) h4

lemma Root.weight (h : G.Root F u) (hy : y ∈ comp F u) : 3*G.M/5 < wt F u (G.S y) := by
  refine propagate (P := fun z => 3*G.M/5 < wt F u (G.S z)) hy ?_ (fun _ _ => h.wt_step)
  have hs := sz_le (show ball F u ⊆ G.S u ∩ near F u from
    subset_inter (h.ok.ball_sub _) (ball_near F u))
  rw [h.ok.sz_ball] at hs
  unfold wt
  linarith only [hs,h.mu,G.d_nn,show G.M = G.d+1 from rfl,sz_nn (G.S u ∩ third F u)]

lemma two_parts (G : Host V) (F : Edges V) (u y : V) :
    sz (G.S y ∩ near F u) + sz (G.S y ∩ third F u) ≤ G.M := by
  rw [← sz_union ((third_disj F u).mono inter_subset_right inter_subset_right), ← G.sz_S y]
  exact sz_le (union_subset inter_subset_left inter_subset_left)

lemma Root.distant (h : G.Root F u) (hy : y ∈ comp F u) (hr : y ∈ rest F u) :
    sz (N F y) ≤ sz (G.S y ∩ near F u) + 3/4*sz (N F y ∩ third F u) := by
  have ha := h.weight hy
  unfold wt at ha
  have hb := G.two_parts F u y
  have hc := sz_le (inter_subset_inter (h.ok.ng y) (Subset.rfl : third F u ⊆ _))
  have hd := h.ok.miss (A := near F u ∪ third F u) y (mem_compl.mp hr)
  rw [inter_union_distrib_left, sz_union ((third_disj F u).mono inter_subset_right inter_subset_right),
    inter_union_distrib_left, rest_miss hr, empty_union, δ] at hd
  linarith only [ha,hb,hc,hd,show G.M = G.d+1 from rfl]

end
end Diamond.Host

/-! Paying for vertices outside the two-step ball, equation (12). -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u : V}

lemma Valid.missing_sum (h : G.Valid F) {A B : Finset V}
    (hd : Disjoint A B) (he : ∀ x ∈ A, ∀ y ∈ B, s(x,y) ∉ F) :
    links G.S A B + (∑ x ∈ A, sz (N F x)) ≤ sz A * G.d := by
  rw [links, ← sum_add_distrib, ← sz_sum_const]
  refine sum_le_sum fun x hx => ?_
  have hm := h.miss (A := B) x (disjoint_left.mp hd hx)
  have hz : N F x ∩ B = ∅ := eq_empty_of_forall_notMem fun y hy =>
    he x hx y (mem_inter.mp hy).2 (mem_N.mp (mem_inter.mp hy).1)
  rw [hz, sz_empty, δ] at hm
  linarith

lemma Valid.pay (h : G.Valid F) {T : Finset V} (ht : T ⊆ rest F u) :
    links G.S T (near F u) + links G.S (third F u) (ball F u) +
      (∑ x ∈ near F u, sz (N F x)) ≤ sz (near F u) * G.d := by
  have h1 : Disjoint (ball F u) (T ∪ third F u) := by
    rw [disjoint_left]
    intro x hx hm
    have hn := ball_near F u hx
    rcases mem_union.mp hm with hxt|hxc
    · exact (mem_rest.mp (ht hxt)).1 hn
    · exact (mem_third.mp hxc).1 hn
  have h2 : Disjoint (Diamond.second F u) T :=
    (rest_disj F u).mono ((second_near _ _).trans subset_union_left) ht
  have h3 : Disjoint T (third F u) := (rest_disj F u).symm.mono ht subset_union_right
  have hb := h.missing_sum h1 (by
    intro x hx y hy e
    have hn := ball_adj hx e
    rcases mem_union.mp hy with hyt|hyc
    · exact (mem_rest.mp (ht hyt)).1 hn
    · exact (mem_third.mp hyc).1 hn)
  have hs := h.missing_sum h2 (fun _ hx _ hy e => near_adj (second_near _ _ hx) e (ht hy))
  rw [G.sym.comm, links_union _ _ h3] at hb
  rw [G.sym.comm] at hs
  rw [near, sum_union (near_disj F u), sz_union (near_disj F u),
    G.sym.comm T _, links_union _ _ (near_disj F u),
    G.sym.comm _ T, G.sym.comm (Diamond.second F u) T]
  linarith only [hb,hs]

lemma Root.total (h : G.Root F u) : 2*sz (block F u) ≤
    G.d*sz (near F u) + (7/4*G.d*sz (third F u)-11/4*links G.S (third F u) (ball F u)) := by
  let T := comp F u ∩ rest F u
  have hT : T ⊆ rest F u := inter_subset_right
  have hd : (∑ x ∈ T, sz (N F x)) ≤ links G.S T (near F u) + 3/4*links (N F) T (third F u) := by
    rw [links, links, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x hx => h.distant (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hl := links_sub (N F) (Subset.rfl : third F u ⊆ _) (subset_univ T)
  rw [links_all,(N_sym F).comm] at hl
  have hc : (∑ x ∈ third F u, sz (N F x)) + links G.S (third F u) (ball F u) ≤
      sz (third F u)*G.d := by
    rw [links, ← sum_add_distrib, ← sz_sum_const]
    refine sum_le_sum fun x hx => ?_
    have hx' := h.ok.link_loss (mem_third.mp hx).1
    unfold overlap δ at hx'
    linarith
  have he := h.ok.hand_block u
  rw [layer_sum F u,inter_eq_right.mpr (ball_comp F u),inter_eq_right.mpr (second_comp F u),
    inter_eq_right.mpr (third_comp F u), ← sum_union (near_disj F u), ← near] at he
  change _ + (∑ x ∈ T, sz (N F x)) = _ at he
  linarith only [he,hd,hl,hc,h.ok.pay hT]

lemma Root.third_part (h : G.Root F u) (A : Finset V) (hs : A ⊆ third F u) :
    sz A * (G.d/4) ≤ links G.S A (ball F u) := by
  refine sum_lower fun x hx => ?_
  have hh := h.three_overlap (hs hx)
  unfold overlap M at hh
  linarith only [hh]

lemma Root.volume_start (h : G.Root F u) :
    2*sz (block F u) ≤ G.d*G.M + G.δ F u*G.d/16 + G.d*sz (second F u \ G.S u) +
      17/4*links G.S (third F u \ G.S u) (ball F u) := by
  have ha := h.third_part _ (inter_subset_left (s₂ := G.S u))
  have hb := h.third_part (third F u \ G.S u) sdiff_subset
  have ht := h.total
  rw [near, sz_union (near_disj F u), h.ok.sz_ball, links_partition _ (third F u) (G.S u)] at ht
  have hs : sz (second F u ∩ G.S u) + sz (third F u ∩ G.S u) ≤ G.δ F u := by
    rw [← sz_union ((third_disj F u).mono (inter_subset_left.trans (second_near _ _)) inter_subset_left),
      ← h.ok.missing]
    change _ ≤ sz (G.S u \ ball F u)
    apply sz_le
    intro y hy
    rcases mem_union.mp hy with h1|h2
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h1).2,(mem_second.mp (mem_inter.mp h1).1).1⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h2).2, fun hh =>
        (mem_third.mp (mem_inter.mp h2).1).1 (ball_near _ _ hh)⟩
  linarith only [ha,hb,ht, mul_le_mul_of_nonneg_right hs G.d_nn,
    mul_nonneg (sz_nn (second F u ∩ G.S u)) G.d_nn,
    congrArg (fun x => x*G.d) (sz_split (Diamond.second F u) (G.S u)),
    congrArg (fun x => x*G.d) (sz_split (third F u) (G.S u))]

end
end Diamond.Host

/-! The cut inside the root star, with unnormalized counts.
An appearance of z at v is equivalent to v ∈ X(z) for z outside S(u). -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]
variable (G : Host V) (F : Edges V) (u z : V)

def X := G.S z ∩ ball F u
def Y := G.S u \ G.X F u z
def gain (v : V) := sz (N F z ∩ G.W u v)
def absent (v : V) := sz (G.Y F u z \ G.S v)
def mean := (∑ v ∈ G.X F u z, G.absent F u z v) / G.overlap F u z

lemma sz_X : sz (G.X F u z) = G.overlap F u z := rfl
lemma X_sub : G.X F u z ⊆ ball F u := inter_subset_right
lemma no_root (hz : z ∉ G.S u) : u ∉ G.X F u z :=
  fun hu => hz ((G.sym z u).mp (mem_inter.mp hu).1)

variable {G F u z} {v : V}

lemma appears (hz : z ∉ G.S u) (hv : v ∈ G.X F u z) : s(u,v) ∈ F :=
  (mem_ball.mp (mem_inter.mp hv).2).resolve_left
    (fun he => G.no_root F u z hz (he ▸ hv))

lemma Valid.x_sub (h : G.Valid F) (u z : V) : G.X F u z ⊆ G.S u :=
  (G.X_sub _ _ _).trans (h.ball_sub _)

lemma Valid.x_in (h : G.Valid F) (u z v : V) :
    sz (G.X F u z ∩ G.S v) = G.overlap F u z - G.t u v + G.absent F u z v := by
  have he : G.S u \ G.S v =
      (G.X F u z \ G.S v) ∪ (G.Y F u z \ G.S v) := by
    have h1 := h.x_sub u z
    ext
    unfold Y
    grind
  unfold t absent
  rw [he, sz_union (by rw [disjoint_left]; unfold Y; grind)]
  linarith only [G.sz_X F u z,sz_split (G.X F u z) (G.S v)]

lemma Valid.gain_le (h : G.Valid F) (u z v : V) :
    G.gain F u z v + G.t u v ≤ G.overlap F u z + G.δ F u + G.absent F u z v := by
  have he := sz_cover (show N F z ∩ G.W u v ⊆
      (G.X F u z ∩ G.S v) ∪ (G.S u \ ball F u) by
    have hn := h.ng z
    unfold X W
    grind)
  rw [h.x_in, show sz (G.S u \ ball F u) = G.δ F u from h.missing u] at he
  unfold gain
  linarith only [he]

lemma Valid.gain_cap (h : G.Valid F) (hz : z ∉ G.S u) (hv : v ∈ G.X F u z) :
    G.gain F u z v + G.t u v ≤ G.d := by
  have hn : u ∉ N F z := fun he => hz (h (flip (mem_N.mp he))).2
  have hs := sz_step (inter_subset_right (s₁ := N F z)) (h.first (appears hz hv))
    (by simp [hn])
  rw [sz_W,M] at hs
  unfold gain
  linarith only [hs]

lemma Valid.gain_other (h : G.Valid F) (hy : z ∉ near F u) (v : V) :
    G.gain F u z v ≤ G.δ F u := by
  have hn := near_miss hy
  unfold gain
  rw [← h.missing]
  apply sz_le
  change N F z ∩ G.W u v ⊆ G.S u \ ball F u
  intro x hx
  refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_inter.mp hx).2).1,fun h1 => ?_⟩
  have hs := mem_inter.mpr ⟨(mem_inter.mp hx).1,h1⟩
  rw [hn] at hs
  exact notMem_empty x hs

lemma Root.miss_cap (h : G.Root F u) (e : s(u,v) ∈ F) :
    G.misses F u v - 2*G.t u v ≤ G.t u v*(G.d-2*G.t u v)-2-G.δ F u*G.d/2 := by
  have hs := sum_lower (A := G.W u v) (f := G.slots F u v)
    (fun x _ => (h.least x).trans (G.slot_ge F u v x))
  rw [sz_W,M] at hs
  have h1 := h.toCore.budget e
  unfold loss at h1
  linarith only [h1,hs,mul_le_mul_of_nonneg_right (h.toCore.t_lt e).le (h.ok.nn u),h.ok.nn u]

lemma Root.cut_point (h : G.Root F u) (hz : z ∉ G.S u) (hv : v ∈ G.X F u z) :
    (G.overlap F u z - 1) * G.absent F u z v + 7*(G.absent F u z v)^2/8 -
      G.d*G.absent F u z v/4 - G.d^2/8 + 2 + G.δ F u*G.d/2 ≤
    links G.S (G.X F u z) (G.Y F u z) := by
  let A := (G.X F u z ∩ G.S v).erase v
  let B := G.Y F u z \ G.S v
  have hA : A ⊆ G.W u v := (erase_subset _ _).trans (inter_subset_inter
    (h.ok.x_sub u z) Subset.rfl)
  have hB : B ⊆ G.P u v := by unfold B Y P U W; grind
  have hu : u ∉ A := fun ha => G.no_root F u z hz (mem_inter.mp (mem_erase.mp ha).2).1
  have he := appears hz hv
  have hm := h.ok.misses_off he hA hB hu (notMem_erase _ _)
  have hle := links_sub G.S (show A ⊆ G.X F u z from (erase_subset _ _).trans inter_subset_left)
    (show B ⊆ G.Y F u z from sdiff_subset)
  have ha : sz A + 1 = G.overlap F u z - G.t u v + G.absent F u z v :=
    (sz_erase (mem_inter.mpr ⟨hv,G.self _⟩)).trans (h.ok.x_in _ _ _)
  have hsz : sz A * sz B = (G.overlap F u z - G.t u v + G.absent F u z v - 1) * G.absent F u z v := by
    rw [show sz A = G.overlap F u z - G.t u v + G.absent F u z v - 1 by linarith only [ha]]
    rfl
  linarith only [hm,hle,hsz,h.miss_cap he,sq_nonneg (G.t u v - (G.d+G.absent F u z v)/4)]

lemma Valid.cut_eq (h : G.Valid F) (u z : V) :
    links G.S (G.X F u z) (G.Y F u z) =
      G.overlap F u z * (G.M - G.overlap F u z) -
        ∑ v ∈ G.X F u z, G.absent F u z v := by
  have he : sz (G.Y F u z) = G.M-G.overlap F u z := by
    rw [Y, sz_diff (h.x_sub u z), sz_S, sz_X]
  rw [← G.sz_X F u z, ← sz_sum_const, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [inter_comm,absent]
  linarith only [sz_split (G.Y F u z) (G.S v),he,G.sz_X F u z]

lemma Root.b_pos (h : G.Root F u) (hz : z ∈ second F u) : 0 < G.overlap F u z :=
  lt_of_lt_of_le (mul_pos (by norm_num) G.M_pos) (h.two_overlap hz)

lemma Root.mean_eq (h : G.Root F u) (hz : z ∈ second F u) :
    ∑ v ∈ G.X F u z, G.absent F u z v = G.overlap F u z * G.mean F u z := by
  rw [mean,mul_div_cancel₀ _ (h.b_pos hz).ne']

omit [Fintype V] in
lemma sum_div_const (A : Finset V) (f : V → ℝ) (c : ℝ) :
    (∑ x ∈ A, f x) / c = ∑ x ∈ A, f x / c := by
  simp only [div_eq_mul_inv, sum_mul]

lemma Root.cut_avg (h : G.Root F u) (ho : z ∉ G.S u) (hz : z ∈ second F u) :
    (2*G.overlap F u z - 1 - G.d/4)*G.mean F u z + 7*(G.mean F u z)^2/8 ≤
      G.d^2/8 - 2 - G.δ F u*G.d/2 + G.overlap F u z*(G.M - G.overlap F u z) := by
  have hb := h.b_pos hz
  have hs := sum_le_sum (s := G.X F u z) (fun _ hv => h.cut_point ho hv)
  simp only [sum_add_distrib, sum_sub_distrib, sz_sum_const, ← sum_div_const, ← mul_sum,
    sz_X, h.mean_eq hz, h.ok.cut_eq] at hs
  have hc := sz_sum_sq (G.X F u z) (G.absent F u z)
  rw [sz_X,h.mean_eq hz] at hc
  have hv : G.overlap F u z*(G.mean F u z)^2 ≤
      ∑ v ∈ G.X F u z, (G.absent F u z v)^2 := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hc]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hv,hs]

end
end Diamond.Host

/-! Averaging over the appearances of each fixed vertex, using the exact
certificate for (16), then interchanging the two finite sums. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u z : V}

lemma Root.local_bound (h : G.Root F u) (ho : z ∉ G.S u) (hz : z ∈ second F u) :
    Vol.Local (G.δ F u/G.d) (1/G.d) (G.overlap F u z/G.d) (G.mean F u z/G.d) := by
  have hd := h.pos
  obtain ⟨h1,h2⟩ := h.two_bounds hz
  have h3 := h.cut_avg ho hz
  rw [M] at h1 h2 h3
  refine ⟨div_pos (h.b_pos hz) hd, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (div_nonneg (sum_nonneg (fun _ _ => sz_nn _)) (h.b_pos hz).le) hd.le
  · field_simp
    linarith only [h1]
  · field_simp
    linarith only [h2]
  · field_simp
    linarith only [h3]

lemma actual_cost {d b μ m t H Y : ℝ} (hd : 0 < d) (hb : 0 < b) (ht : 0 < t)
    (h1 : Y ≤ b*d) (h2 : Y ≤ b*(b+μ+m))
    (hc : 1/(b/d) + t*min 1 (b/d+μ/d+m/d) ≤ H) :
    d*d + t*Y ≤ d*H*b := by
  rcases le_total (1:ℝ) (b/d+μ/d+m/d) with he|he
  · rw [min_eq_left he] at hc
    field_simp at hc
    linarith only [mul_le_mul_of_nonneg_left hc hd.le, mul_le_mul_of_nonneg_left h1 ht.le]
  · rw [min_eq_right he] at hc
    field_simp at hc
    linarith only [hc, mul_le_mul_of_nonneg_left h2 ht.le]

variable (G : Host V) (F : Edges V) (u z : V)
def due : ℝ := if z ∈ second F u then G.d else 17/4*G.overlap F u z
def value (v : V) := G.gain F u z v + G.t u v

variable {G F u z} {t H : ℝ}
lemma Root.appearance (h : G.Root F u) (ho : z ∉ G.S u)
    (cert : Vol.Good (G.δ F u/G.d) (1/G.d) t H) :
    G.d * G.due F u z + t * (∑ v ∈ G.X F u z, G.value F u z v) ≤
      G.d*H*G.overlap F u z := by
  by_cases hz : z ∈ second F u
  · rw [due, ite_eq_left hz]
    have h1 := sum_upper (A := G.X F u z) (f := G.value F u z) (fun _ hv => h.ok.gain_cap ho hv)
    have h2 := sum_le_sum (s := G.X F u z) (fun v _ => h.ok.gain_le u z v)
    rw [sz_X] at h1
    rw [sum_add_distrib (f := fun _ => G.overlap F u z + G.δ F u), sz_sum_const,
      sz_X, h.mean_eq hz] at h2
    refine actual_cost h.pos (h.b_pos hz) cert.ht h1 ?_
      (cert.hcost _ _ (h.local_bound ho hz))
    rw [mul_add (G.overlap F u z) (G.overlap F u z + G.δ F u)]
    exact h2
  · rw [due, ite_eq_right hz]
    have hn : z ∉ near F u :=
      fun hy => (mem_union.mp hy).elim (fun hb => ho (h.ok.ball_sub u hb)) hz
    have h1 : ∑ v ∈ G.X F u z, G.value F u z v ≤ G.overlap F u z * (67/125*G.d) := by
      rw [← sz_X]
      refine sum_upper fun v hv => ?_
      have ht := (h.toCore.constants (appears ho hv) h.least (h.ok.nn u)).2
      unfold value
      linarith only [ht,h.ok.gain_other hn v]
    have hb : 0 ≤ G.overlap F u z := sz_nn _
    linarith only [mul_le_mul_of_nonneg_left h1 cert.ht.le,
      mul_le_mul_of_nonneg_right cert.hother (mul_nonneg G.d_nn hb)]

/-- Counting each appearance first by z, then by the root neighbor v. -/
lemma swap (G : Host V) (F : Edges V) (u : V) (f : V → V → ℝ) :
    (∑ z ∈ (G.S u)ᶜ, ∑ v ∈ G.X F u z, f z v) =
      ∑ v ∈ N F u, ∑ z ∈ G.S v \ G.S u, f z v := by
  have he (z : V) (hz : z ∈ (G.S u)ᶜ) :
      G.X F u z = (N F u).filter (fun v => z ∈ G.S v) := by
    ext v
    rw [mem_filter, G.sym v z]
    have hn := mem_compl.mp hz
    have h1 : u ∉ G.S z := fun he => hn ((G.sym z u).mp he)
    simp only [X,ball,mem_inter,mem_insert]
    grind
  have hp (v : V) : G.S v \ G.S u = ((G.S u)ᶜ).filter (fun z => z ∈ G.S v) := by
    ext z
    simp [and_comm]
  calc
    _ = ∑ z ∈ (G.S u)ᶜ, ∑ v ∈ N F u, if z ∈ G.S v then f z v else 0 :=
      sum_congr rfl fun z hz => by rw [he z hz, sum_filter]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [hp, sum_filter]

lemma cost_floor (G : Host V) (F : Edges V) (u : V) :
    G.d*sz (Diamond.second F u \ G.S u) + 17/4*links G.S (third F u \ G.S u) (ball F u) ≤
      ∑ z ∈ (G.S u)ᶜ, G.due F u z := by
  have hd : Disjoint (Diamond.second F u \ G.S u) (third F u \ G.S u) :=
    (third_disj F u).mono (sdiff_subset.trans (second_near F u)) sdiff_subset
  have he : (∑ z ∈ Diamond.second F u \ G.S u, G.due F u z) =
      G.d*sz (Diamond.second F u \ G.S u) := by
    rw [mul_comm, ← sz_sum_const]
    exact sum_congr rfl fun z hz => by simp only [due,(mem_sdiff.mp hz).1,ite_true]
  have hc : (∑ z ∈ third F u \ G.S u, G.due F u z) =
      17/4*links G.S (third F u \ G.S u) (ball F u) := by
    rw [links,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have hn : z ∉ Diamond.second F u :=
      fun hs => (mem_third.mp (mem_sdiff.mp hz).1).1 (second_near _ _ hs)
    rw [due, ite_eq_right hn]
    rfl
  rw [← he, ← hc, ← sum_union hd]
  refine sum_le_sum_of_subset_of_nonneg (by intro x hx; rw [mem_compl]; grind) fun z _ _ => ?_
  unfold due
  split
  · exact G.d_nn
  · exact mul_nonneg (by norm_num) (sz_nn _)

variable (G : Host V) (F : Edges V) (u : V)
def amount := ∑ v ∈ N F u, G.t u v
def gains := ∑ v ∈ N F u, ∑ z ∈ G.S v \ G.S u, G.gain F u z v
def squares := ∑ v ∈ N F u, G.t u v ^ 2

lemma appearance_count :
    (∑ v ∈ N F u, ∑ _ ∈ G.S v \ G.S u, (1:ℝ)) = G.amount F u := by
  simp only [sz_sum_const, mul_one, amount]
  exact sum_congr rfl (fun v _ => G.t_comm v u)

lemma gain_eq :
    (∑ v ∈ N F u, ∑ z ∈ G.S v \ G.S u, G.value F u z v) = G.gains F u + G.squares F u := by
  simp only [gains, squares, value, sum_add_distrib, sz_sum_const]
  congr 1
  exact sum_congr rfl fun v _ => by rw [← Host.t,G.t_comm v u,pow_two]

variable {G F u}
lemma Root.charge_all (h : G.Root F u) (cert : Vol.Good (G.δ F u/G.d) (1/G.d) t H) :
    G.d*(2*sz (block F u) - G.d*G.M - G.δ F u*G.d/16) +
      t*(G.gains F u + G.squares F u) ≤ G.d*H*G.amount F u := by
  have he : (∑ z ∈ (G.S u)ᶜ, G.overlap F u z) = G.amount F u := by
    have he' := G.swap F u (fun _ _ => 1)
    rw [appearance_count] at he'
    simpa only [sz_sum_const,mul_one,sz_X] using he'
  have hs := sum_le_sum (s := (G.S u)ᶜ)
    (fun _ ho => h.appearance (mem_compl.mp ho) cert)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, he, G.swap F u (G.value F u),
    gain_eq] at hs
  have hb := h.volume_start
  linarith only [hs,mul_le_mul_of_nonneg_left hb G.d_nn,
    mul_le_mul_of_nonneg_left (G.cost_floor F u) G.d_nn]

end
end Diamond.Host

/-! Lower bounds on total gains, and completion of the square. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u : V}

lemma Valid.inner (h : G.Valid F) (u : V) (v : V) (hv : v ∈ N F u) :
    G.t u v ≤ G.d - sz (N F v ∩ G.S u) := by
  have hh := sz_step (show N F v ∩ G.S u ⊆ G.W u v by
    have hn := h.ng v
    unfold W
    grind) (h.second (mem_N.mp hv)) (by simp [h.no v])
  rw [sz_W,M] at hh
  linarith

lemma Root.gain_at (h : G.Root F u) (v : V) (hv : v ∈ N F u) :
    G.M*G.d+2 ≤ links (N F) (G.S u) (G.S u) +
      2*∑ z ∈ G.S v \ G.S u, G.gain F u z v := by
  have e := flip (mem_N.mp hv)
  have hh := h.ok.star_le v u
  rw [G.W_comm v u] at hh
  unfold links at hh
  unfold gain links
  linarith only [G.two_K,h.high e,hh]

lemma Root.inner_total (h : G.Root F u) :
    G.amount F u + G.δ F u*(G.δ F u+1) ≤ G.M*G.d - links (N F) (G.S u) (G.S u) := by
  have he : sz (G.S u \ N F u) = G.δ F u + 1 := by
    rw [sz_diff (h.ok.ng _), sz_S, M, δ]; ring
  let f := fun v => G.d - sz (N F v ∩ G.S u)
  have h1 : G.amount F u ≤ ∑ v ∈ N F u, f v := sum_le_sum (h.ok.inner u)
  have h2 : sz (G.S u \ N F u) * G.δ F u ≤ ∑ v ∈ G.S u \ N F u, f v :=
    sum_lower fun v _ => (h.least v).trans (sub_le_sub_left (sz_inter_left _ _) _)
  have h3 := sum_sdiff (f := f) (h.ok.ng u)
  have h4 : (∑ v ∈ G.S u, f v) = G.M*G.d - links (N F) (G.S u) (G.S u) := by
    dsimp [f]
    rw [sum_sub_distrib, sz_sum_const, sz_S]
    rfl
  rw [he] at h2
  linarith only [h1,h2,h3,h4]

lemma Root.gains_lower (h : G.Root F u) :
    (G.d-G.δ F u)*(G.amount F u + G.δ F u*(G.δ F u+1) + 2) ≤ 2*G.gains F u := by
  have hs := sum_le_sum (s := N F u) h.gain_at
  rw [sz_sum_const, sum_add_distrib, sz_sum_const, ← mul_sum] at hs
  rw [δ,sub_sub_cancel]
  have hm := mul_le_mul_of_nonneg_left h.inner_total (sz_nn (N F u))
  unfold δ at hm
  unfold gains
  linarith only [hs,hm]

lemma majorize {d μ n A B Y L t H : ℝ} (hn : 0 < n) (ht : 0 < t)
    (h1 : n*(A + μ*(μ+1) + 2) ≤ 2*Y)
    (h2 : A^2 ≤ n*B) (h3 : d*L + t*(Y+B) ≤ d*H*A) :
    d*L ≤ n*((d*H-t*n/2)^2/(4*t) - t*(μ*(μ+1)/2+1)) := by
  field_simp
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ n*t^2 by positivity),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg t),mul_le_mul_of_nonneg_left h3
      (show 0 ≤ n*t by positivity),sq_nonneg (n*(d*H-t*n/2)-2*t*A)]

lemma rescale {d μ t H : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hs : μ/d/16+(1-μ/d)*((H-t*(1-μ/d)/2)^2/(4*t) -
      t*(μ/d*(μ/d+1/d)/2+(1/d)^2)) < 19/20+1/d) :
    μ*d^2/16+(d-μ)*((d*H-t*(d-μ)/2)^2/(4*t) - t*(μ*(μ+1)/2+1)) <
      19/20*d^3+d^2 := by
  field_simp at hs ⊢
  linarith only [hs]

theorem Root.size (h : G.Root F u) :
    2*sz (block F u) < 2*G.d*G.M - G.d^2/20 := by
  have hd := h.pos
  have h1 : G.δ F u/G.d ≤ 43/250 := (div_le_iff₀ hd).mpr h.mu
  have h2 : 1/G.d ≤ 1/4 := by rw [div_le_iff₀ hd]; linarith only [h.four]
  obtain ⟨t,H,hc⟩ := Vol.certificate _ _ (div_nonneg (h.ok.nn u) hd.le) h1
    (by positivity) h2
  have hn : 0 < G.d-G.δ F u := by linarith only [hd,h.mu]
  have hs : (G.amount F u)^2 ≤ (G.d-G.δ F u)*G.squares F u := by
    rw [δ,sub_sub_cancel]
    exact sz_sum_sq _ _
  have hb := majorize hn hc.ht h.gains_lower hs (h.charge_all hc)
  have he := rescale hd hc.ht hc.hsize
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [M] at hb ⊢
  linarith only [hb,he]

theorem Root.matching_room (h : G.Root F u) :
    sz (block F u) < 2*(G.K-G.d^2/80) := by
  linarith only [h.size,G.two_K]

end
end Diamond.Host

/-! Small selected cuts cannot separate two majorities on a selected edge.
The bound below uses the first four terms of (18) without positive parts. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u v w : V}

lemma Valid.off_subset (h : G.Valid F) {A B : Finset V} (ha : A ⊆ B) :
    links (N F) A B ≤ sz A * (sz B - 1) := by
  refine sum_upper fun x hx => ?_
  have he := sz_step (inter_subset_right (s₁ := N F x)) (ha hx) (by simp [h.no x])
  linarith only [he]

lemma half_cross (G : Host V) (F : Edges V) (v w : V) (T : Finset V) :
    links (N F) (G.W v w ∩ T) (G.U v w ∩ Tᶜ) +
    links (N F) (G.P v w ∩ T) (G.W v w ∩ Tᶜ) ≤ links (N F) T Tᶜ := by
  have hd : Disjoint (G.W v w ∩ T) (G.P v w ∩ T) := by
    rw [disjoint_left]
    unfold P
    grind
  have h1 := links_sub (N F) (Subset.rfl : G.W v w ∩ T ⊆ _)
    (inter_subset_right (s₁ := G.U v w) (s₂ := Tᶜ))
  have h2 := links_sub (N F) (Subset.rfl : G.P v w ∩ T ⊆ _)
    (inter_subset_right (s₁ := G.W v w) (s₂ := Tᶜ))
  apply (add_le_add h1 h2).trans
  rw [← links_union _ _ hd]
  exact links_sub _ (union_subset inter_subset_right inter_subset_right) Subset.rfl

lemma Valid.half (h : G.Valid F) (v w : V) (T : Finset V) :
    links (N F) (G.W v w ∩ T) (G.U v w) + links (N F) (G.P v w ∩ T) (G.W v w) ≤
      sz (G.W v w ∩ T)*(sz (G.U v w ∩ T)-1) +
        sz (G.P v w ∩ T)*sz (G.W v w ∩ T) + links (N F) T Tᶜ := by
  rw [links_parts _ _ _ T, links_parts _ (G.P v w ∩ T) _ T]
  linarith only [G.half_cross F v w T, h.off_subset (inter_subset_inter (G.W_sub v w)
    (Subset.rfl : T ⊆ _)),links_le (N F) (G.P v w ∩ T) (G.W v w ∩ T)]

lemma loss_eq (G : Host V) (F : Edges V) (v w : V) :
    G.loss F v w = sz (G.W v w)*(G.d+sz (G.P v w)) -
      (links (N F) (G.W v w) (G.U v w) + links (N F) (G.P v w) (G.W v w)) := by
  rw [(N_sym F).comm (G.P v w) _]
  unfold loss slots
  simp only [sum_sub_distrib, sz_sum_const, misses, links]
  ring

lemma complement_sz (T A : Finset V) : sz (A ∩ Tᶜ) = sz A - sz (A ∩ T) := by
  linarith only [sz_partition A T]

lemma Valid.cut (h : G.Valid F) (v w : V) (T : Finset V) :
    let i := sz (G.W v w ∩ T)
    let j := sz (G.P v w ∩ T)
    let s := G.M-G.t v w-i
    i*(G.M-(i+j)) + s*(i+j-G.t v w) + i*(2*G.t v w-j) + s*j ≤
      G.loss F v w + 2*links (N F) T Tᶜ := by
  have h1 := h.half v w T
  rw [split_up] at h1
  have h2 := h.half v w Tᶜ
  rw [compl_compl,(N_sym F).comm Tᶜ T, complement_sz T (G.W v w),
    complement_sz T (G.P v w), complement_sz T (G.U v w), sz_P, sz_W, sz_U, split_up] at h2
  dsimp only
  rw [loss_eq, sz_W, sz_P, links_sides _ (G.W v w) T, links_sides _ (G.P v w) T]
  rw [M] at h2 ⊢
  linarith only [h1,h2]

lemma small_impossible (d M t i j B L : ℝ) (hm : M=d+1) (hd : 0 ≤ d)
    (ht : 2*t ≤ M) (hB : B ≤ d^2/10) (hi : i ≤ M-t-i) (hk : M/2 ≤ i+j)
    (h1 : i*(M-(i+j)) + (M-t-i)*(i+j-t) + i*(2*t-j) + (M-t-i)*j ≤ L + 2*B)
    (h2 : L ≤ t*(M-15*t/8)) : False := by
  have hc : 0 ≤ 9*M/16-7*t/8 := by linarith
  have gap : 7*M^2/32 ≤ 2*B := by
    linarith only [h1,h2, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hk),
      mul_nonneg (show 0 ≤ M/2-t by linarith) hc,sq_nonneg (i+t-M/2)]
  subst M
  linarith only [gap,hB,hd,sq_nonneg d]

lemma Core.cut_side (h : G.Core F) (e : s(v,w) ∈ F)
    {T : Finset V} (hb : links (N F) T Tᶜ ≤ G.d^2/10)
    (hi : sz (G.W v w ∩ T) ≤ sz (G.W v w ∩ Tᶜ)) :
    sz (G.U v w ∩ T) < G.M/2 := by
  rw [split_up]
  rw [complement_sz, sz_W] at hi
  by_contra! hk
  exact small_impossible G.d G.M _ _ _ _ _ rfl G.d_nn
    (by rw [M]; linarith only [h.t_lt e]) hb hi hk (h.ok.cut v w T) (h.relax e)

lemma Core.cut_step (h : G.Core F) {T : Finset V} (hb : links (N F) T Tᶜ ≤ G.d^2/10)
    (e : s(v,w) ∈ F) (hv : G.M/2 < sz (G.S v ∩ T)) : G.M/2 < sz (G.S w ∩ T) := by
  rcases le_total (sz (G.W v w ∩ T)) (sz (G.W v w ∩ Tᶜ)) with hi|hi
  · have hs := sz_le (inter_subset_inter (show G.S v ⊆ G.U v w from subset_union_left)
      (Subset.rfl : T ⊆ _))
    linarith only [hv,hs,h.cut_side e hb hi]
  · have hb' : links (N F) Tᶜ Tᶜᶜ ≤ G.d^2/10 := by rw [compl_compl, (N_sym F).comm]; exact hb
    have hm := h.cut_side e hb' (by rw [compl_compl]; exact hi)
    have hs := sz_le (inter_subset_inter (show G.S w ⊆ G.U v w from subset_union_right)
      (Subset.rfl : Tᶜ ⊆ _))
    have hn := sz_partition (G.S w) T
    rw [sz_S] at hn
    linarith only [hm,hs,hn]

lemma Core.majority (h : G.Core F) {T : Finset V} (hb : links (N F) T Tᶜ ≤ G.d^2/10)
    (hv : v ∈ comp F u) (hw : w ∈ comp F u) (hm : G.M/2 < sz (G.S v ∩ T)) :
    G.M/2 < sz (G.S w ∩ T) :=
  propagate_from (P := fun x => G.M/2 < sz (G.S x ∩ T)) hv hw hm
    (fun _ _ => h.cut_step hb)

lemma Root.majority (h : G.Root F u) (hv : v ∈ comp F u) :
    G.M/2 < sz (G.S v ∩ comp F u) := by
  have hs := sz_le (subset_inter (h.ok.ball_sub u) (ball_comp F u))
  rw [h.ok.sz_ball,M] at hs
  apply h.toCore.majority _ (root_mem F u) hv
  · rw [M]
    linarith only [hs,h.mu,G.d_nn]
  · rw [comp_cut]
    positivity

end
end Diamond.Host

/-! The loss at a cut with no selected crossing edges. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u v w x : V}

omit [Fintype V] in
lemma stars_sum (G : Host V) (v w : V) (T : Finset V) :
    sz (G.S v ∩ T) + sz (G.S w ∩ T) = 2*sz (G.W v w ∩ T) + sz (G.P v w ∩ T) := by
  rw [← sz_union_inter, ← union_inter_distrib_right]
  have he : G.S v ∩ T ∩ (G.S w ∩ T) = G.W v w ∩ T := by ext; unfold W; grind
  rw [he, ← U, split_up]
  ring

lemma Root.exterior_union (h : G.Root F u) (e : s(v,w) ∈ F) (hv : v ∈ comp F u) :
    sz (G.U v w ∩ (comp F u)ᶜ) < G.M/2 := by
  have hc : 2*sz (G.W v w ∩ (comp F u)ᶜ) + sz (G.P v w ∩ (comp F u)ᶜ) < G.M := by
    rw [← stars_sum,complement_sz,complement_sz,sz_S,sz_S]
    linarith only [h.majority hv, h.majority (adj_mem e hv)]
  have hb : links (N F) (comp F u)ᶜ (comp F u)ᶜᶜ = 0 := by
    rw [compl_compl,(N_sym F).comm,comp_cut]
  rcases le_total (sz (G.W v w ∩ (comp F u)ᶜ)) (sz (G.W v w ∩ (comp F u))) with hi|hi
  · apply h.toCore.cut_side e
    · rw [hb]; positivity
    · rw [compl_compl]; exact hi
  rw [split_up]
  by_contra! hk
  let i := sz (G.W v w ∩ (comp F u)ᶜ)
  let j := sz (G.P v w ∩ (comp F u)ᶜ)
  have ht : 2*G.t v w ≤ G.M := by rw [M]; linarith only [h.toCore.t_lt e]
  have hi' := sz_partition (G.W v w) (comp F u)
  rw [sz_W] at hi'
  have h1 : 0 ≤ G.M-G.t v w-i := by dsimp [i]; linarith only [hi',sz_nn (G.W v w ∩ comp F u)]
  have h2 : (G.M-G.t v w)/2 ≤ i := by dsimp [i]; linarith only [hi,hi']
  have h3 : 0 ≤ 2*G.t v w-G.M+3*i := by linarith only [h2,G.t_nn v w,G.M_pos]
  have cut := h.ok.cut v w (comp F u)ᶜ
  rw [hb] at cut
  have b1 : i*(2*G.t v w-G.M+3*i) ≤ G.loss F v w := by
    linarith only [cut, mul_nonneg h1 (show 0 ≤ i+j-G.t v w by linarith only [hk,ht]),
      mul_nonneg h1 (show 0 ≤ j from sz_nn _),
      mul_le_mul_of_nonneg_left hc.le (show 0 ≤ i from sz_nn _)]
  have b2 : (G.M^2-G.t v w^2)/4 ≤ i*(2*G.t v w-G.M+3*i) := by
    linarith only [mul_le_mul_of_nonneg_right h2 h3,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ G.M-G.t v w by linarith only [ht,G.M_pos])]
  linarith only [b1,b2,h.toCore.max_loss e,sq_pos_of_pos G.M_pos,
    pow_le_pow_left₀ (show 0 ≤ 2*G.t v w by linarith only [G.t_nn v w]) ht 2]

lemma Root.exterior_size (h : G.Root F u) (e : s(v,w) ∈ F) (hv : v ∈ comp F u) :
    sz (G.W v w ∩ (comp F u)ᶜ) + sz (G.P v w ∩ (comp F u)ᶜ) ≤ G.d/2 := by
  have hs := h.exterior_union e hv
  rw [M] at hs
  rw [← split_up]
  unfold sz d at *
  have hn : 2 * (G.U v w ∩ (comp F u)ᶜ).card < G.n + 1 := by
    exact_mod_cast (show 2*((G.U v w ∩ (comp F u)ᶜ).card:ℝ) < (G.n:ℝ)+1 by linarith)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (show (G.U v w ∩ (comp F u)ᶜ).card*2 ≤ G.n by omega)

lemma slots_outside (G : Host V) (F : Edges V) (u v w : V)
    (h : G.Valid F) (hx : x ∈ G.W v w ∩ (comp F u)ᶜ) :
    G.M - sz (G.U v w ∩ (comp F u)ᶜ) ≤ G.slots F v w x := by
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  have hs : N F x ∩ G.U v w ⊆ G.U v w ∩ (comp F u)ᶜ := by
    intro y hy
    exact mem_inter.mpr ⟨(mem_inter.mp hy).2,mem_compl.mpr fun hh =>
      mem_compl.mp h2 (adj_mem (flip (mem_N.mp (mem_inter.mp hy).1)) hh)⟩
  have he := sz_step hs (mem_inter.mpr ⟨G.W_sub v w h1,h2⟩) (by simp [h.no x])
  rw [M,slots]
  linarith only [he]

lemma Valid.slots_inside (h : G.Valid F) (e : s(v,w) ∈ F) (hv : v ∈ comp F u) :
    2*sz (G.W v w ∩ (comp F u)ᶜ) + sz (G.P v w ∩ (comp F u)ᶜ) ≤
      ∑ x ∈ G.W v w ∩ comp F u, G.slots F v w x := by
  have hw := adj_mem e hv
  have ht (y : V) (hy : y ∈ comp F u) : sz (G.S y ∩ (comp F u)ᶜ) ≤ G.slots F v w y := by
    have hs := h.miss y (show y ∉ (comp F u)ᶜ by simp [hy])
    have hz : N F y ∩ (comp F u)ᶜ = ∅ := by
      ext z
      have hn := N_comp hy
      simp only [mem_inter, mem_compl, notMem_empty, iff_false]
      grind
    rw [hz,sz_empty,add_zero] at hs
    exact hs.trans (G.slot_ge F v w y)
  have hsub : ({v,w} : Finset V) ⊆ G.W v w ∩ comp F u := by
    exact insert_subset (mem_inter.mpr ⟨h.first e,hv⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨h.second e,hw⟩))
  have hs := sum_le_sum_of_subset_of_nonneg (f := G.slots F v w) hsub
    (fun x _ _ => h.slot_nn v w x)
  rw [sum_pair (h e).1] at hs
  rw [← stars_sum]
  exact (add_le_add (ht v hv) (ht w hw)).trans hs

lemma no_cross (F : Edges V) (u : V) (A B : Finset V) :
    links (N F) A B = links (N F) (A ∩ comp F u) (B ∩ comp F u) +
      links (N F) (A ∩ (comp F u)ᶜ) (B ∩ (comp F u)ᶜ) := by
  have h1 : links (N F) (A ∩ comp F u) (B ∩ (comp F u)ᶜ) = 0 := links_zero
    (fun _ hx _ hy he => mem_compl.mp (mem_inter.mp hy).2 (N_comp (mem_inter.mp hx).2 he))
  have h2 : links (N F) (A ∩ (comp F u)ᶜ) (B ∩ comp F u) = 0 := links_zero
    (fun _ hx _ hy he => mem_compl.mp (mem_inter.mp hx).2
      (N_comp (mem_inter.mp hy).2 ((N_sym F _ _).mp he)))
  rw [links_sides _ _ (comp F u), links_parts _ _ _ (comp F u),
    links_parts _ (A ∩ (comp F u)ᶜ) _ (comp F u), h1,h2,zero_add,add_zero]

lemma Valid.exterior_miss (h : G.Valid F) (e : s(v,w) ∈ F) (hv : v ∈ comp F u) :
    let i := sz (G.W v w ∩ (comp F u)ᶜ)
    let j := sz (G.P v w ∩ (comp F u)ᶜ)
    i*(2*G.t v w-j) + (G.M-G.t v w-i-1)*j ≤ G.misses F v w - 2*G.t v w := by
  have hs := h.private_cap (mem_inter.mpr ⟨h.first e,hv⟩)
    (mem_inter.mpr ⟨h.second e,adj_mem e hv⟩) (inter_subset_left (s₂ := comp F u))
  have hp : sz (G.P v w ∩ comp F u) = 2*G.t v w - sz (G.P v w ∩ (comp F u)ᶜ) := by
    rw [← sz_P]
    linarith only [sz_partition (G.P v w) (comp F u)]
  have hw : sz (G.W v w ∩ comp F u) = G.M-G.t v w-sz (G.W v w ∩ (comp F u)ᶜ) := by
    rw [← sz_W]
    linarith only [sz_partition (G.W v w) (comp F u)]
  rw [hp,hw] at hs
  dsimp only
  rw [misses,sz_W,sz_P,no_cross F u]
  linarith only [hs,links_le (N F) (G.W v w ∩ (comp F u)ᶜ) (G.P v w ∩ (comp F u)ᶜ)]

/-- Inequality (19), with an extra private count available if needed. -/
lemma Core.exterior_loss (h : G.Core F) (e : s(v,w) ∈ F) (hv : v ∈ comp F u) :
    let i := sz (G.W v w ∩ (comp F u)ᶜ)
    let j := sz (G.P v w ∩ (comp F u)ᶜ)
    i*(G.d+3+2*G.t v w-i) + j*(G.d-G.t v w-3*i) ≤ G.t v w*(G.d-2*G.t v w)-2 := by
  have hs := sum_lower (A := G.W v w ∩ (comp F u)ᶜ) (f := G.slots F v w)
    (fun _ hx => G.slots_outside F u v w h.ok hx)
  rw [split_up,M] at hs
  have hm := h.ok.exterior_miss e hv
  dsimp only [M] at hm
  have hb := h.budget e
  have he : (∑ x ∈ G.W v w, G.slots F v w x) =
      (∑ x ∈ G.W v w ∩ comp F u, G.slots F v w x) +
      (∑ x ∈ G.W v w ∩ (comp F u)ᶜ, G.slots F v w x) := by
    rw [← sum_union (by rw [disjoint_left]; simp only [mem_inter,mem_compl]; grind)]
    congr 1
    ext
    simp only [mem_inter,mem_union,mem_compl]
    tauto
  rw [loss, he] at hb
  dsimp only
  linarith only [hs,hm,hb,h.ok.slots_inside e hv,sz_nn (G.P v w ∩ (comp F u)ᶜ)]

end
end Diamond.Host

/-! Bounding the number of conflicts with the rest of the selection. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section

lemma exterior_small {x y z : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : z ≤ 1/2) (hs : x+y ≤ 1/2)
    (h : x*(1+2*z-x) + y*(1-z-3*x) < z-2*z^2) : x < 1/10 := by
  have he : 0 ≤ 1-z-3*x := by
    by_contra! hn
    have h1 := mul_le_mul_of_nonpos_right (show y ≤ 1/2-x by linarith) hn.le
    have h2 : 0 ≤ z*(3*x-1/2) := mul_nonneg hz (by linarith)
    linarith only [h1,h2,h,sq_nonneg (x-3/8),sq_nonneg (z-1/4)]
  have hp : 0 < 1-12*x+12*x^2 := by
    linarith only [h,mul_nonneg hy he,sq_nonneg (z-(1-2*x)/4)]
  by_contra! hh
  linarith only [hp,mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 9/10-x by linarith)]

lemma quartic {x : ℝ} (hl : 1/80 ≤ x) (hu : x ≤ 1/10) :
    57600*x^4-230400*x^3+28640*x^2-960*x+1 < 0 := by
  have hx : 0 < x := by linarith
  have h1 : 1 ≤ 90*x-800*x^2 := by
    linarith only [mul_nonneg (show 0 ≤ 80*x-1 by linarith) (show 0 ≤ 1-10*x by linarith)]
  have h2 : -224640*x^2+27840*x-870 < 0 := by
    linarith only [sq_nonneg (449280*x-27840)]
  linarith only [h1, mul_neg_of_pos_of_neg hx h2, mul_le_mul_of_nonneg_right hu
    (show 0 ≤ x^3 by positivity)]

lemma exterior_poly {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : z ≤ 1/2) (hs : x+y ≤ 1/2)
    (h : x*(1+2*z-x) + y*(1-z-3*x) < z-2*z^2) : x^2/2+x*y < 1/160 := by
  have hu := exterior_small hx hy hz ht hs h
  by_contra! hbad
  have hl : 1/80 ≤ x := by
    linarith only [hbad, mul_le_mul_of_nonneg_right hs hx, sq_nonneg x]
  have hp : 0 < x := by linarith
  let w := 1/(160*x) - x/2
  have hw : w ≤ y := by
    dsimp [w]
    field_simp
    linarith only [hbad]
  have hp' : 0 < 1-12*x+12*x^2-6*y+20*x*y+y^2 := by
    linarith only [h,sq_nonneg (z-(1-2*x+y)/4)]
  have hw' : 0 < 1-12*x+12*x^2-6*w+20*x*w+w^2 := by
    linarith only [hp', mul_nonneg (sub_nonneg.mpr hw)
      (show 0 ≤ 6-20*x-y-w by linarith)]
  have he : (160*x)^2*(1-12*x+12*x^2-6*w+20*x*w+w^2) =
      57600*x^4-230400*x^3+28640*x^2-960*x+1 := by
    dsimp [w]
    field_simp
    ring
  linarith only [he, quartic hl hu.le,mul_pos (show 0 < (160*x)^2 by positivity) hw']

lemma exterior_estimate {d t i j : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (ht' : 2*t < d)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hs : i+j ≤ d/2)
    (h : i*(d+3+2*t-i)+j*(d-t-3*i) ≤ t*(d-2*t)-2) : i^2/2+i*j < d^2/160 := by
  have he : i/d*(1+2*(t/d)-i/d)+j/d*(1-t/d-3*(i/d)) < t/d-2*(t/d)^2 := by
    field_simp
    linarith only [h,hi]
  have h1 : t/d ≤ 1/2 := by field_simp; linarith
  have h2 : i/d + j/d ≤ 1/2 := by field_simp; linarith
  have hp := exterior_poly (div_nonneg hi hd.le) (div_nonneg hj hd.le)
    (div_nonneg ht hd.le) h1 h2 he
  field_simp at hp ⊢
  linarith only [hp]

variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u v w : V}

lemma support_links {A : Finset V} (h : supp F ⊆ A) (B C : Finset V) :
    links (N F) B C = links (N F) (B ∩ A) (C ∩ A) := by
  rw [links_arcs, links_arcs]
  refine sum_congr rfl fun p hp => ?_
  have he := mem_arcs.mp hp
  simp [h (mem_left he),h (mem_right he)]

lemma supp_outer (F : Edges V) (u : V) : supp (F \ block F u) ⊆ (comp F u)ᶜ := by
  intro v hv
  obtain ⟨w,e⟩ := mem_supp.mp hv
  obtain ⟨he,hn⟩ := mem_sdiff.mp e
  exact mem_compl.mpr fun h => hn (mem_block.mpr ⟨he,h⟩)

namespace Host
lemma Valid.outer_count (h : G.Valid F) (u v w : V) :
    let i := sz (G.W v w ∩ (comp F u)ᶜ)
    let j := sz (G.P v w ∩ (comp F u)ᶜ)
    G.h (F \ block F u) v w ≤ i^2/2+i*j := by
  have he := h.sub (show F \ block F u ⊆ F from sdiff_subset)
  have hs := he.eq v w
  rw [support_links (supp_outer F u) (G.W v w) (G.U v w),
      support_links (supp_outer F u) (G.W v w) (G.P v w)] at hs
  have h1 := he.off_subset (inter_subset_inter (G.W_sub v w)
    (Subset.rfl : (comp F u)ᶜ ⊆ _))
  rw [split_up] at h1
  dsimp only
  linarith only [h1,hs,sz_nn (G.W v w ∩ (comp F u)ᶜ),
    links_le (N (F \ block F u)) (G.W v w ∩ (comp F u)ᶜ) (G.P v w ∩ (comp F u)ᶜ)]

/-- Per-edge bound for a component rooted at maximum selected degree. -/
theorem Root.exterior (h : G.Root F u) {e : Sym2 V} (he : e ∈ block F u) :
    sz (G.closed (F \ block F u) e) < G.d^2/160 := by
  induction e using Sym2.ind with
  | _ v w =>
    obtain ⟨e,hv⟩ := mem_block.mp he
    exact (h.ok.outer_count u v w).trans_lt (exterior_estimate h.pos (G.t_nn v w)
      (h.toCore.t_lt e) (sz_nn _) (sz_nn _) (h.exterior_size e hv)
      (h.toCore.exterior_loss e hv))

end Host
end
end Diamond

/-! Estimates for a dense set of universal vertices of a conflict graph.
The parameters B and L below denote F' and its universal edges. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

structure Dense (G : Host V) (B L : Edges V) (b : ℝ) : Prop where
  ok : G.Valid B
  sub : L ⊆ B
  ne : L.Nonempty
  sees : ∀ e ∈ L, ∀ f ∈ B, G.sees e f
  four : 4 ≤ G.d
  small : b ≤ G.d^2/80
  many : 2*(G.K-sz L) ≤ 4*(sz B-G.K)+6*b

variable {G : Host V} {B L : Edges V} {b : ℝ} {x y z v w : V}

lemma Valid.deficit (h : G.Valid B) :
    (∑ x ∈ supp B, G.δ B x) = sz (supp B)*G.d-2*sz B := by
  unfold δ
  rw [sum_sub_distrib, sz_sum_const,h.hand_on Subset.rfl]

lemma Valid.independent (h : G.Valid B) {T A : Finset V} (ha : A ⊆ T)
    (hi : ∀ x ∈ A, ∀ y ∈ A, s(x,y) ∉ B) :
    links (N B) T T ≤ sz T*(sz T-1)-sz A*(sz A-1) := by
  have e : links (N B) A A = 0 := links_zero
    fun x hx y hy hn => hi x hx y hy (mem_N.mp hn)
  have h1 := h.off_subset (show T \ A ⊆ T from sdiff_subset)
  have h2 := links_le (N B) A (T \ A)
  rw [sz_diff ha] at h1 h2
  rw [links_partition _ T A, inter_eq_right.mpr ha, links_split _ A T A,
      inter_eq_right.mpr ha,e]
  linarith only [h1,h2]

lemma Valid.cut_degree (h : G.Valid B) (x : V) (hx : x ∈ supp B) :
    sz (G.S x ∩ (supp B)ᶜ) ≤ G.δ B x := by
  have hs := h.miss x (show x ∉ (supp B)ᶜ by simp [hx])
  have hn : N B x ∩ (supp B)ᶜ = ∅ := eq_empty_of_forall_notMem fun _ hv =>
    mem_compl.mp (mem_inter.mp hv).2 (N_supp _ _ (mem_inter.mp hv).1)
  rwa [hn,sz_empty,add_zero] at hs

lemma Valid.support_cut (h : G.Valid B) :
    links G.S (supp B) (supp B)ᶜ ≤ sz (supp B)*G.d - 2*sz B := by
  rw [← h.deficit]
  exact sum_le_sum h.cut_degree

omit [Fintype V] in
lemma Dense.valid (h : G.Dense B L b) : G.Valid L := h.ok.sub h.sub
omit [Fintype V] in
lemma Dense.pos (h : G.Dense B L b) : 0 < G.d := by linarith only [h.four]
lemma Dense.supp_ne (h : G.Dense B L b) : (Diamond.supp L).Nonempty := by
  obtain ⟨e,he⟩ := h.ne
  induction e using Sym2.ind with
  | _ u v => exact ⟨u,mem_left he⟩

omit [Fintype V] in
lemma Dense.edge (h : G.Dense B L b) : ∃ v w, s(v,w) ∈ L := by
  obtain ⟨e,he⟩ := h.ne
  induction e using Sym2.ind with
  | _ u v => exact ⟨u,v,he⟩

lemma Dense.upper (h : G.Dense B L b) : sz B - G.K ≤ G.d^2/16 := by
  obtain ⟨v,w,e⟩ := h.edge
  have he : G.closed B s(v,w) = B := filter_true_of_mem (h.sees _ e)
  have hs := h.ok.global_bound (h.sub e)
  rw [Host.h,he] at hs
  linarith

lemma Dense.limit (h : G.Dense B L b) :
    2*(G.K-sz L) ≤ 13*G.d^2/40 := by linarith only [h.upper,h.many,h.small]

lemma Dense.cover (h : G.Dense B L b) (e : s(v,w) ∈ L) : supp B ⊆ G.U v w := by
  intro x hx
  obtain ⟨y,f⟩ := mem_supp.mp hx
  rcases (G.sees_iff _ _ _ _).mp (h.sees _ e _ f) with h1|h2
  · exact G.W_sub _ _ h1.1
  · exact h2.2

lemma Dense.inter (h : G.Dense B L b) (e : s(v,w) ∈ L) (hx : v ∉ G.S x) :
    insert v (N B x) ⊆ G.W v w := by
  refine insert_subset (h.valid.first e) ?_
  intro y hy
  have hn : x ∉ G.W v w := fun hw => hx ((G.sym v x).mp (mem_inter.mp hw).1)
  exact ((G.sees_iff _ _ _ _).mp (h.sees _ e _ (mem_N.mp hy))).resolve_left
    (fun hh => hn hh.1) |>.1

lemma Dense.inter_size (h : G.Dense B L b) (e : s(v,w) ∈ L) (hx : v ∉ G.S x) :
    sz (N B x) + 1 ≤ sz (G.W v w) := by
  have he := sz_le (h.inter e hx)
  rwa [sz_insert (show v ∉ N B x from fun hy => hx (h.ok.ng _ hy))] at he

lemma Dense.missing (h : G.Dense B L b) (hv : v ∈ supp L) (hx : v ∉ G.S x) :
    sz (supp B) - G.M ≤ G.δ B x := by
  obtain ⟨w,e⟩ := mem_supp.mp hv
  have h1 := sz_le (h.cover e)
  have h2 := h.inter_size e hx
  rw [sz_U] at h1
  rw [sz_W] at h2
  rw [M] at h1 h2
  rw [M,δ]
  linarith only [h1,h2]

lemma Dense.indep (h : G.Dense B L b) (hx : x ∈ supp L)
    (hy : y ∉ G.S x) (hz : z ∉ G.S x) : s(y,z) ∉ B := by
  obtain ⟨w,e⟩ := mem_supp.mp hx
  intro f
  rcases (G.sees_iff _ _ _ _).mp (h.sees _ e _ f) with h1|h2
  · exact hy (mem_inter.mp h1.1).1
  · exact hz (mem_inter.mp h2.1).1

lemma Dense.total_limit (h : G.Dense B L b) :
    (∑ x ∈ supp L, G.δ B x) ≤ sz (supp L)*G.d - 2*sz L := by
  rw [← h.valid.deficit]
  exact sum_le_sum fun x _ => sub_le_sub_left (sz_le (N_sub h.sub x)) _

end
end Diamond.Host

/-! Positive excess. The low vertices see the entire universal support. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
variable {G : Host V} {B L : Edges V} {b r p : ℝ} {x y : V}

lemma Dense.support_bounds (h : G.Dense B L b) (hq : G.K < sz B)
    (hr : sz (supp B) = G.M+r) : 1 ≤ r ∧ r < G.d/2 := by
  have hd := h.ok.hand_on (Subset.rfl : supp B ⊆ _)
  have hs := sum_upper (A := supp B) (f := fun x => sz (N B x)) (fun x _ => h.ok.degree x)
  rw [hd] at hs
  have he : G.M < sz (supp B) := by
    by_contra! bad
    linarith only [hs,G.two_K,hq,mul_le_mul_of_nonneg_right bad G.d_nn]
  obtain ⟨v,w,e⟩ := h.edge
  have hx := sz_le (h.cover e)
  rw [sz_U] at hx
  have h1 := h.ok.local_bound (h.sub e)
  have hu : G.closed B s(v,w) = B := filter_true_of_mem (h.sees _ e)
  rw [Host.h,hu] at h1
  constructor
  · rw [← G.sz_S v] at he
    have hm := sz_strict he
    rw [sz_S] at hm
    linarith
  · by_contra! ht
    linarith only [hq,h1,mul_nonpos_of_nonneg_of_nonpos (G.t_nn v w)
      (show G.d - 2*G.t v w ≤ 0 by linarith only [hx,hr,ht])]

lemma Dense.low_star (h : G.Dense B L b) (hr : sz (supp B) = G.M+r)
    (hx : G.δ B x < r) : supp L ⊆ G.S x := by
  intro v hv
  by_contra hh
  linarith only [hr,hx,h.missing hv hh]

lemma Dense.p_range (h : G.Dense B L b) (hq : G.K < sz B) (hr : sz (supp B) = G.M+r)
    (hp : sz (supp L) = G.M-p) : 0 ≤ p ∧ p ≤ G.d := by
  have hr1 := (h.support_bounds hq hr).1
  have hlow : ∃ x ∈ supp B, G.δ B x < r := by
    by_contra! hn
    have hs := sum_lower hn
    rw [h.ok.deficit,hr,M] at hs
    have he := G.two_K
    rw [M] at he
    linarith only [hs,hq,he,hr1,sq_nonneg r]
  obtain ⟨x,_,hx⟩ := hlow
  obtain ⟨y,hy⟩ := h.supp_ne
  have hs := sz_le (h.low_star hr hx)
  rw [sz_S] at hs
  have hm : G.M = G.d+1 := rfl
  constructor <;> linarith only [one_le_sz hy,hs,hp,hm]

lemma Dense.low_cut (h : G.Dense B L b) (hr : sz (supp B) = G.M+r)
    (hp : sz (supp L) = G.M-p) (x : V) :
    sz (N B x ∩ (supp B \ supp L)) ≤ p + G.δ B x := by
  by_cases hx : G.δ B x < r
  · have hs := sz_le (show N B x ∩ (supp B \ supp L) ⊆ G.S x \ supp L by
      have hn := h.ok.ng x
      grind)
    rw [sz_diff (h.low_star hr hx),sz_S,hp] at hs
    linarith only [hs,h.ok.nn x]
  · have hs := sz_inter_right (N B x) (supp B \ supp L)
    rw [sz_diff (supp_sub h.sub),hp,hr] at hs
    linarith

lemma Dense.excess (h : G.Dense B L b) (hq : G.K < sz B) (hr : sz (supp B) = G.M+r)
    (hp : sz (supp L) = G.M-p) : sz B - G.K ≤ r*p := by
  have hr1 := (h.support_bounds hq hr).1
  by_cases hx : ∃ x ∈ supp L, G.δ B x < r
  · obtain ⟨x,hx,hlo⟩ := hx
    let T := supp L
    let Y := supp B \ T
    let Z := supp B \ G.S x
    have hT : T ⊆ supp B := supp_sub h.sub
    have hZ : Z ⊆ Y := by
      have ht : T ⊆ G.S x := h.low_star hr hlo
      unfold Z Y
      grind
    have hy : sz Y = r+p := by
      rw [show Y = supp B \ supp L by rfl,sz_diff hT,hr,hp]
      ring
    have hz : r ≤ sz Z := by
      have hs := sz_inter_right (supp B) (G.S x)
      rw [sz_S] at hs
      change r ≤ sz (supp B \ G.S x)
      linarith only [hs,hr,sz_split (supp B) (G.S x)]
    have hi := h.ok.independent hZ (fun _ ha _ hb =>
      h.indep hx (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2)
    rw [hy] at hi
    have h1 : links (N B) Y Y ≤ 2*r*p+p*(p-1) := by
      linarith only [hi,mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ sz Z+r-1 by linarith)]
    have h2 : (∑ w ∈ T, sz (N B w)) + links (N B) T Y ≤ sz T*(G.d+p) := by
      rw [links,← sum_add_distrib]
      refine sum_upper fun w _ => ?_
      have hc := h.low_cut hr hp w
      unfold δ at hc
      linarith only [hc]
    have h3 : 2*sz B = (∑ w ∈ T, sz (N B w)) + links (N B) T Y + links (N B) Y Y := by
      have hs : (∑ w ∈ Y, sz (N B w)) = links (N B) T Y + links (N B) Y Y := by
        have he : links (N B) Y (supp B) = ∑ w ∈ Y, sz (N B w) := by
          exact sum_congr rfl fun w _ => by rw [inter_eq_left.mpr (N_supp B w)]
        rw [← he,links_split _ Y (supp B) T,inter_eq_right.mpr hT,(N_sym B).comm Y T]
      rw [← h.ok.hand_on (Subset.rfl : supp B ⊆ _), add_assoc, ← hs, add_comm]
      exact (sum_sdiff hT).symm
    have ht : sz T = G.M-p := hp
    rw [ht,M] at h2
    have hk := G.two_K
    rw [M] at hk
    linarith only [h1,h2,h3,hk]
  · push Not at hx
    have hs := (sum_lower hx).trans (sum_le_sum_of_subset_of_nonneg
      (supp_sub h.sub) (fun x _ _ => h.ok.nn x))
    rw [hp,h.ok.deficit,hr,M] at hs
    have hk := G.two_K
    rw [M] at hk
    have hp0 := (h.p_range hq hr hp).1
    linarith only [hs,hk,hr1,mul_nonneg (show 0 ≤ r by linarith) hp0]

end
end Diamond.Host

/-! Counting low vertices and missing pairs in the positive-excess case. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section

lemma low_estimate {d p r v : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < d/5)
    (hr : d/4 < r) (hr' : r < d/2)
    (hv : r*(d+1-p-v) ≤ 4*r*p+3*d^2/40-p*d)
    (h1 : v*(v-1) + p*(2*d+1-p) ≤ 4*r*p+3*d^2/40)
    (h2 : v*(v-1) + p*(2*d+1-p) ≤ 13*d^2/40) : False := by
  have hl : 1+7*d/20 ≤ v ∨ 1+17*d/20-3*p ≤ v := by
    rcases le_total p (3*d/40) with h|h
    · left
      have he : d+1-p-3*d/10 ≤ v := by
        by_contra! hn
        have hs := mul_lt_mul_of_pos_left hn (show 0 < r by linarith)
        linarith only [hs,hv,mul_le_mul_of_nonneg_right hr.le
          (show 0 ≤ 3*d/10-4*p by linarith)]
      linarith
    · right
      by_contra! hn
      have hs := mul_lt_mul_of_pos_left hn (show 0 < r by linarith)
      linarith only [hs,hv,mul_le_mul_of_nonneg_right hr'.le
        (show 0 ≤ 2*p-3*d/20 by linarith)]
  rcases le_total p (d/6) with h|h
  · have he : 1+7*d/20 ≤ v := by rcases hl with hl|hl <;> linarith
    have hs : (7*d/20)^2 ≤ v*(v-1) := by
      linarith only [pow_le_pow_left₀ (show 0 ≤ 7*d/20 by positivity)
        (show 7*d/20 ≤ v-1 by linarith) 2, he, hd]
    linarith only [hs,h1,hp,mul_le_mul_of_nonneg_right hr'.le hp,
      pow_le_pow_left₀ hp h 2,sq_pos_of_pos hd]
  · have he : 1+d/4 ≤ v := by rcases hl with hl|hl <;> linarith
    have hs : (d/4)^2 ≤ v*(v-1) := by
      linarith only [pow_le_pow_left₀ (show 0 ≤ d/4 by positivity)
        (show d/4 ≤ v-1 by linarith) 2, he, hd]
    linarith only [hs,h2,hp,mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2*d-p-d/6 by linarith),sq_pos_of_pos hd]

variable {V : Type*} [Fintype V]
variable {G : Host V} {B L : Edges V} {b r p : ℝ} {x y : V}

lemma Dense.p_quad (h : G.Dense B L b) (hp : sz (supp L) = G.M-p) :
    p*(2*G.d+1-p) ≤ 2*(G.K-sz L) := by
  have hs := h.valid.offdiag (supp L)
  rw [h.valid.internal Subset.rfl,hp,M] at hs
  have hk := G.two_K
  rw [M] at hk
  linarith only [hs,hk]

lemma Dense.p_small (h : G.Dense B L b) (hq : G.K < sz B) (hr : sz (supp B) = G.M+r)
    (hp : sz (supp L) = G.M-p) : p < G.d/5 := by
  obtain ⟨hp0,hpd⟩ := h.p_range hq hr hp
  have hm := (h.p_quad hp).trans h.limit
  by_contra! hn
  linarith only [hp0,hm,sq_pos_of_pos h.pos,mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ 2*G.d-p-G.d/5 by linarith only [hpd,h.pos])]

lemma Dense.no_pair (h : G.Dense B L b) (hr : sz (supp B) = G.M+r)
    (hp : sz (supp L) = G.M-p) (hpr : p < r) (hx : G.δ B x < r)
    (hy : G.δ B y < r) : s(x,y) ∉ L := by
  intro e
  have hu := sz_le (h.cover e)
  have hw := sz_le (subset_inter (h.low_star hr hx) (h.low_star hr hy))
  have he := sz_union_inter (G.S x) (G.S y)
  rw [sz_S,sz_S] at he
  unfold U at hu
  linarith only [hu,hw,he,hp,hr,hpr]

lemma Dense.r_bound (h : G.Dense B L b) (hq : G.K < sz B) (hr : sz (supp B) = G.M+r)
    (hp : sz (supp L) = G.M-p) : r ≤ G.d/4 := by
  by_contra! hr'
  let A := (supp L).filter fun x => G.δ B x < r
  have hA : A ⊆ supp L := filter_subset _ _
  have hv : r*(sz (supp L)-sz A) ≤ sz (supp L)*G.d-2*sz L := by
    have hs : sz (supp L \ A)*r ≤ ∑ x ∈ supp L \ A, G.δ B x := by
      refine sum_lower fun x hx => ?_
      by_contra! hn
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
    rw [sz_diff hA, mul_comm] at hs
    exact hs.trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun x _ _ => h.ok.nn x)).trans h.total_limit)
  have hp' := h.p_small hq hr hp
  have hpr : p < r := by linarith only [hp',hr',h.pos]
  have hi := h.valid.independent hA (fun _ hx _ hy => h.no_pair hr hp hpr
    (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  rw [h.valid.internal Subset.rfl,hp,M] at hi
  rw [hp,M] at hv
  have hk := G.two_K
  rw [M] at hk
  have hq' := h.excess hq hr hp
  apply low_estimate (v := sz A) h.pos (h.p_range hq hr hp).1 hp' hr'
    (h.support_bounds hq hr).2
  · linarith only [hv,hk,hq',h.many,h.small]
  · linarith only [hi,hk,hq',h.many,h.small]
  · linarith only [hi,hk,h.limit]

lemma Dense.positive (h : G.Dense B L b) (hq : G.K < sz B) :
    sz (supp L) ≤ G.M ∧ links G.S (supp L) (supp L)ᶜ ≤ 6*b ∧ 0 < b := by
  let p := G.M - sz (supp L)
  let r := sz (supp B) - G.M
  have hr : sz (supp B) = G.M+r := by dsimp [r]; ring
  have hp : sz (supp L) = G.M-p := by dsimp [p]; ring
  have hp0 := (h.p_range hq hr hp).1
  have he := (h.excess hq hr hp).trans (mul_le_mul_of_nonneg_right (h.r_bound hq hr hp) hp0)
  refine ⟨by linarith only [hp,hp0],?_,?_⟩
  · have ht := h.valid.support_cut
    rw [hp] at ht
    linarith only [ht,he,h.many,G.two_K]
  · have hdp : 0 < G.d*p := by linarith only [he,hq]
    linarith only [he,h.many,h.p_quad hp,hp0,hdp,
      mul_le_mul_of_nonneg_right (h.p_small hq hr hp).le hp0]

end
end Diamond.Host

/-! When the clique of universal vertices itself has more than M endpoints. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
variable {G : Host V} {B L : Edges V} {b r : ℝ} {x y z w : V}

lemma Dense.slack (h : G.Dense B L b) (hr : sz (supp L) = G.M+r) (hr0 : 0 < r)
    (x : V) : r ≤ G.δ L x := by
  have hn : ¬supp L ⊆ G.S x := by
    intro hs
    have hm := sz_le hs
    rw [sz_S] at hm
    linarith
  obtain ⟨v,hv,hvx⟩ := not_subset.mp hn
  have he := sz_le (supp_sub h.sub)
  have hc := h.missing hv hvx
  have hs := sz_le (N_sub h.sub x)
  unfold δ at *
  linarith

lemma Dense.small_union (h : G.Dense B L b) (hr : sz (supp L) = G.M+r)
    (e : s(y,z) ∈ L) (hy : y ∉ G.S x) :
    sz (G.U y z ∩ (supp L)ᶜ) ≤ G.δ L x-r := by
  have hs := h.inter_size e hy
  rw [sz_W,M] at hs
  have hm := sz_le (N_sub h.sub x)
  rw [complement_sz, inter_eq_right.mpr ((supp_sub h.sub).trans (h.cover e)),hr,sz_U,δ]
  linarith only [hs,hm]

lemma Dense.star_low (h : G.Dense B L b) (hr : sz (supp L) = G.M+r)
    (hx : ∀ a ∈ supp L, G.δ L x ≤ G.δ L a)
    (e : s(y,z) ∈ L) (hy : y ∉ G.S x) :
    sz (G.S y ∩ (supp L)ᶜ) ≤ G.δ L y-r ∧ sz (G.S z ∩ (supp L)ᶜ) ≤ G.δ L z-r := by
  have hs := h.small_union hr e hy
  have h1 := sz_le (inter_subset_inter (show G.S y ⊆ G.U y z from subset_union_left)
    (Subset.rfl : (supp L)ᶜ ⊆ _))
  have h2 := sz_le (inter_subset_inter (show G.S z ⊆ G.U y z from subset_union_right)
    (Subset.rfl : (supp L)ᶜ ⊆ _))
  constructor <;> linarith only [h1,h2,hs,hx _ (mem_left e),hx _ (mem_right e)]

lemma Dense.on_neighbors (h : G.Dense B L b) (hr : sz (supp L) = G.M+r)
    (hx : ∀ a ∈ supp L, G.δ L x ≤ G.δ L a) (hw : w ∈ N L x) :
    sz (G.S w ∩ (supp L)ᶜ) ≤ G.δ L w-r := by
  by_cases he : ∃ y ∈ supp L \ G.S x, s(y,w) ∈ L
  · obtain ⟨y,hy,ey⟩ := he
    exact (h.star_low hr hx ey (mem_sdiff.mp hy).2).2
  let Y := supp L \ G.S x
  have hy : r ≤ sz Y := by
    have hs := sz_inter_right (supp L) (G.S x)
    rw [sz_S] at hs
    unfold Y
    linarith only [hs,hr,sz_split (supp L) (G.S x)]
  have hyw : Y ⊆ G.S w := by
    intro y hym
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hym
    obtain ⟨z,ey⟩ := mem_supp.mp h1
    have hint := h.inter ey h2 (mem_insert_of_mem (N_sub h.sub x hw))
    exact (G.sym y w).mp (mem_inter.mp hint).1
  have hd : Disjoint Y (insert w (N L w)) := by
    rw [disjoint_left]
    intro y hym hny
    rcases mem_insert.mp hny with rfl|e
    · exact (mem_sdiff.mp hym).2 (h.valid.ng x hw)
    · exact he ⟨_,hym,flip (mem_N.mp e)⟩
  have hs : Y ∪ insert w (N L w) ⊆ G.S w ∩ supp L :=
    union_subset (subset_inter hyw sdiff_subset)
      (subset_inter (insert_subset (G.self _) (h.valid.ng _))
        (insert_subset (N_supp _ _ hw) (N_supp _ _)))
  have hm := sz_le hs
  rw [sz_union hd,sz_insert (h.valid.no _)] at hm
  rw [complement_sz,sz_S,M,δ]
  linarith only [hy,hm]

lemma Dense.free (h : G.Dense B L b) (hr : sz (supp L) = G.M+r) (hr0 : 0 < r)
    (x : V) (hx : ∀ a ∈ supp L, G.δ L x ≤ G.δ L a) :
    links G.S (supp L) (supp L)ᶜ ≤ 2*(G.K-sz L)+r*(G.δ L x-r) := by
  let A := N L x ∪ (supp L \ G.S x)
  have ha : A ⊆ supp L := union_subset (N_supp L x) sdiff_subset
  have hn : Disjoint (N L x) (supp L \ G.S x) :=
    disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h2).2 (h.valid.ng _ h1))
  have hs : G.d-(G.δ L x-r) ≤ sz A := by
    have he := sz_inter_right (supp L) (G.S x)
    rw [sz_S] at he
    rw [show sz A = _ from sz_union hn, δ]
    linarith only [he,hr,sz_split (supp L) (G.S x)]
  let f (w : V) := G.δ L w - sz (G.S w ∩ (supp L)ᶜ)
  have hf : ∀ w ∈ A, r ≤ f w := by
    intro w hw
    dsimp [f]
    rcases mem_union.mp hw with h1|h2
    · linarith only [h.on_neighbors hr hx h1]
    · obtain ⟨z,e⟩ := mem_supp.mp (mem_sdiff.mp h2).1
      linarith only [(h.star_low hr hx e (mem_sdiff.mp h2).2).1]
  have he := (sum_lower hf).trans (sum_le_sum_of_subset_of_nonneg ha
    (fun w hw _ => sub_nonneg.mpr (h.valid.cut_degree w hw)))
  dsimp [f] at he
  rw [sum_sub_distrib,h.valid.deficit,hr] at he
  unfold links
  linarith only [he,mul_le_mul_of_nonneg_right hs hr0.le,G.two_K]

lemma Dense.large (h : G.Dense B L b) (hq : sz B ≤ G.K)
    (hr : sz (supp L) = G.M+r) (hr0 : 0 < r) :
    r < G.d/3 ∧ links G.S (supp L) (supp L)ᶜ ≤ 8*b ∧ 0 < b := by
  obtain ⟨x,_,hx⟩ := exists_min_image _ (G.δ L) h.supp_ne
  have hm := sum_lower hx
  rw [h.valid.deficit,hr] at hm
  have hn := sub_nonneg.mpr (h.slack hr hr0 x)
  have hs : (G.M+r)*(G.δ L x-r)+r*(r+1) ≤ 6*b := by
    have hk := G.two_K
    rw [M] at hm hk ⊢
    linarith only [hm,hk,h.many,hq]
  have he : r^2+r ≤ 6*b := by
    linarith only [hs,mul_nonneg (add_nonneg G.M_pos.le hr0.le) hn]
  have hr' : r < G.d/3 := by
    by_contra! bad
    linarith only [he,h.small,hr0,pow_le_pow_left₀ (show 0 ≤ G.d/3 by linarith only [G.d_nn]) bad 2,
      sq_nonneg G.d]
  refine ⟨hr',?_,by linarith only [he,hr0,sq_nonneg r]⟩
  have hg : 3*r ≤ G.M+r := by rw [M]; linarith
  linarith only [h.free hr hr0 x hx,h.many,hq,hs,
    mul_le_mul_of_nonneg_right hg hn,sq_nonneg r,hr0]

theorem Dense.cut (h : G.Dense B L b) :
    sz (supp L) ≤ G.M + G.d/3 ∧ links G.S (supp L) (supp L)ᶜ ≤ 8*b ∧ 0 ≤ b := by
  rcases lt_or_ge G.K (sz B) with hq|hq
  · obtain ⟨h1,h2,h3⟩ := h.positive hq
    exact ⟨by linarith only [h1,h.pos],by linarith,h3.le⟩
  rcases le_or_gt (sz (supp L)) G.M with hs|hs
  · have hc := h.valid.support_cut
    have he := mul_le_mul_of_nonneg_right hs G.d_nn
    have hm : 0 ≤ b := by
      linarith only [he,hc,links_nn G.S (supp L) (supp L)ᶜ,G.two_K,h.many,hq]
    exact ⟨by linarith only [hs,h.pos],by linarith only [he,hc,hm,G.two_K,h.many,hq],hm⟩
  · obtain ⟨h1,h2,h3⟩ := h.large hq (show sz (supp L) = G.M+(sz (supp L)-G.M) by ring)
      (sub_pos.mpr hs)
    exact ⟨by linarith,h2,h3.le⟩

end
end Diamond.Host

/-! From the cut around the universal endpoints to the cut around the
component. A zero spare-color count is impossible in a high-count core. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
variable {G : Host V} {F B L : Edges V} {b : ℝ} {u : V}

lemma Dense.majority (h : G.Dense B L b) :
    ∃ x ∈ supp L, G.M/2 < sz (G.S x ∩ supp L) := by
  by_contra! bad
  have hs : 2*sz L ≤ sz (supp L)*(G.M/2-1) := by
    rw [← h.valid.hand_on (Subset.rfl : supp L ⊆ _)]
    refine sum_upper fun x hx => ?_
    have he := sz_step (subset_inter (h.valid.ng x) (N_supp L x))
      (mem_inter.mpr ⟨G.self _,hx⟩) (h.valid.no _)
    linarith only [he,bad x hx]
  have hn : 0 ≤ G.M/2-1 := by rw [M]; linarith only [h.four]
  have he := mul_le_mul_of_nonneg_right h.cut.1 hn
  have hk := G.two_K
  rw [M] at he hs hk
  linarith only [hs,he,hk,h.limit,sq_nonneg G.d,G.d_nn]

lemma move_cut {T C : Finset V} (ht : T ⊆ C)
    (hm : ∀ y ∈ C, G.M/2 < sz (G.S y ∩ T)) :
    links G.S C Cᶜ ≤ links G.S T Tᶜ := by
  have he : links G.S (C \ T) Cᶜ ≤ links G.S (C \ T) T := by
    refine sum_le_sum fun y hy => ?_
    have h1 := hm y (mem_sdiff.mp hy).1
    have h2 := sz_le (inter_subset_inter (Subset.rfl : G.S y ⊆ _) ht)
    rw [complement_sz,sz_S]
    linarith only [h1,h2]
  have hdis : Disjoint Cᶜ (C \ T) :=
    disjoint_left.mpr fun _ hx hy => mem_compl.mp hx (mem_sdiff.mp hy).1
  have hsub : Cᶜ ∪ (C \ T) ⊆ Tᶜ := by
    intro x hx
    rw [mem_compl]
    rcases mem_union.mp hx with h|h
    · exact fun hh => mem_compl.mp h (ht hh)
    · exact (mem_sdiff.mp h).2
  rw [links_partition _ C T, inter_eq_right.mpr ht]
  apply (add_le_add le_rfl he).trans
  rw [G.sym.comm T Cᶜ, ← links_union _ _ hdis,G.sym.comm]
  exact links_sub _ Subset.rfl hsub

lemma Dense.block_cut (h : G.Dense B L b) (core : G.Core F) (hb : B ⊆ block F u) :
    links G.S (comp F u) (comp F u)ᶜ ≤ 8*b := by
  obtain ⟨x,hx,hm⟩ := h.majority
  have hs : supp L ⊆ comp F u := (supp_sub (h.sub.trans hb)).trans (supp_block _ _)
  have hc : links (N F) (supp L) (supp L)ᶜ ≤ G.d^2/10 := by
    have ht : links (N F) (supp L) (supp L)ᶜ ≤ links G.S (supp L) (supp L)ᶜ :=
      links_mono core.ok.ng Subset.rfl Subset.rfl
    linarith only [ht,h.cut.2.1,h.small]
  exact (move_cut hs (fun _ hy => core.majority hc (hs hx) hy hm)).trans h.cut.2.1

lemma Dense.strict (h : G.Dense B L b) (core : G.Core F) (hb : B ⊆ F) : 0 < b := by
  by_contra! hn
  have hq : sz B ≤ G.K := by
    by_contra! he
    linarith only [hn,(h.positive he).2.2]
  have ht : sz (supp L) ≤ G.M := by
    by_contra! hs
    have hh := h.large hq (show sz (supp L) = G.M+(sz (supp L)-G.M) by ring) (sub_pos.mpr hs)
    linarith only [hn,hh.2.2]
  have hm : ∀ x ∈ supp L, G.S x ⊆ supp L := by
    intro x hx y hy
    by_contra bad
    have hs : 1 ≤ sz (G.S x ∩ (supp L)ᶜ) :=
      one_le_sz (mem_inter.mpr ⟨hy,mem_compl.mpr bad⟩)
    have he := links_sub G.S (singleton_subset_iff.mpr hx) (Subset.rfl : (supp L)ᶜ ⊆ _)
    rw [links_single] at he
    linarith only [hs,he,hn,h.cut.2.1]
  obtain ⟨v,w,e⟩ := h.edge
  have hu := sz_le (show G.U v w ⊆ supp L from
    union_subset (hm _ (mem_left e)) (hm _ (mem_right e)))
  rw [sz_U] at hu
  linarith only [hu,ht,core.t_pos (hb (h.sub e))]

end
end Diamond.Host

/-! Every conflict between two sides of a cut gives at least two ordered
pairs of host cut links. A pair determines the conflict. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section

lemma two_preimages {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β)
    (h : ∀ b ∈ B, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x = b ∧ f y = b) :
    2*sz B ≤ sz A := by
  let T := A.filter fun x => f x ∈ B
  have hT : ∀ x ∈ T, f x ∈ B := fun _ hx => (mem_filter.mp hx).2
  have he : (∑ b ∈ B, sz (T.filter fun x => f x = b)) = sz T := by
    simpa [sz] using sum_fiberwise_of_maps_to hT (fun _ => (1 : ℝ))
  rw [mul_comm]
  refine le_trans ?_ (sz_le (show T ⊆ A from filter_subset _ _))
  rw [← he]
  refine sum_lower fun b hb => ?_
  obtain ⟨x,hx,y,hy,hne,h1,h2⟩ := h b hb
  have hs : ({x,y} : Finset α) ⊆ T.filter (fun z => f z = b) := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h1.symm ▸ hb⟩,h1⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,h2.symm ▸ hb⟩,h2⟩
  have hl := sz_le hs
  rw [sz_insert (by simp [hne]),sz_singleton] at hl
  linarith only [hl]

namespace Host
variable {V : Type*} [Fintype V]
variable (G : Host V) (F : Edges V) (u : V)

def crossing := (comp F u ×ˢ (comp F u)ᶜ).filter fun p => p.2 ∈ G.S p.1
def pairs := (block F u ×ˢ (F \ block F u)).filter fun p => G.sees p.1 p.2
def endpoints (p : (V × V) × V × V) : Sym2 V × Sym2 V :=
  (s(p.1.1,p.2.1),s(p.1.2,p.2.2))

lemma sz_crossing : sz (G.crossing F u) = links G.S (comp F u) (comp F u)ᶜ := by
  rw [crossing, sz_filter, sum_product, links_eq]
lemma sz_pairs : sz (G.pairs F u) =
    ∑ e ∈ block F u, sz (G.closed (F \ block F u) e) := by
  rw [pairs, sz_filter, sum_product]
  simp only [closed,sz_filter]

variable {G F u}
lemma Core.total (h : G.Core F) (u : V) :
    2*(∑ e ∈ block F u, sz (G.closed (F \ block F u) e)) ≤
      (links G.S (comp F u) (comp F u)ᶜ)^2 := by
  rw [← sz_pairs, ← sz_crossing, sq]
  have hs : sz (G.crossing F u) * sz (G.crossing F u) =
      sz (G.crossing F u ×ˢ G.crossing F u) := by simp [sz]
  rw [hs]
  apply two_preimages _ _ endpoints
  rintro ⟨e,f⟩ hp
  obtain ⟨hm,hsee⟩ := mem_filter.mp hp
  obtain ⟨he,hf⟩ := mem_product.mp hm
  change e ∈ block F u at he
  change f ∈ F \ block F u at hf
  change G.sees e f at hsee
  obtain ⟨a,b,x,y,rfl,rfl,hx,hbx,hay⟩ := hsee
  obtain ⟨hab,ha⟩ := mem_block.mp he
  have hb := adj_mem hab ha
  have hx' := supp_outer F u (mem_left hf)
  have hy' := supp_outer F u (mem_right hf)
  have h1 : (a,y) ∈ G.crossing F u := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hy'⟩,hay⟩
  have h2 : (b,x) ∈ G.crossing F u := mem_filter.mpr ⟨mem_product.mpr ⟨hb,hx'⟩,hbx⟩
  exact ⟨((a,y),(b,x)),mem_product.mpr ⟨h1,h2⟩,((b,x),(a,y)),mem_product.mpr ⟨h2,h1⟩,
    fun heq => (h.ok hab).1 (congrArg (fun p => p.1.1) heq),
    Prod.ext rfl Sym2.eq_swap,Prod.ext Sym2.eq_swap rfl⟩

/-- The sum of even the numbers of outside conflicts is bounded by (23). -/
theorem Dense.total {B L : Edges V} {b : ℝ} (h : G.Dense B L b) (core : G.Core F)
    (hs : B ⊆ block F u) :
    (∑ e ∈ block F u, sz (G.closed (F \ block F u) e)) ≤ 4/5*b*G.K := by
  have h1 := pow_le_pow_left₀ (links_nn _ _ _) (h.block_cut core hs) 2
  have hb := h.cut.2.2
  have h2 := mul_le_mul_of_nonneg_right h.small hb
  have h3 : G.d^2/2 ≤ G.K := by rw [K,M]; linarith only [G.d_nn]
  linarith only [core.total u,h1,h2,mul_le_mul_of_nonneg_left h3 hb]

end Host
end
end Diamond

/-! Partitions into singletons and compatible pairs. A perfect matching
with padding vertices gives such a partition on the original vertices. -/
namespace Diamond
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {I : Type*}

structure Groups (R : I → I → Prop) (A : Finset I) (g : I → ℕ) : Prop where
  small : ∀ j, (A.filter fun x => g x = j).card ≤ 2
  sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y → g x ≠ g y

lemma min_groups [Finite I] (R : I → I → Prop) (A : Finset I) :
    ∃ g, Groups R A g ∧ ∀ f, Groups R A f → (A.image g).card ≤ (A.image f).card := by
  let P := fun k => ∃ g, Groups R A g ∧ (A.image g).card = k
  have he : ∃ k, P k := by
    obtain ⟨g,hg⟩ := Countable.exists_injective_nat I
    refine ⟨_,g,⟨fun j => ?_,fun x _ y _ h _ he => h (hg he)⟩,rfl⟩
    exact le_trans (card_le_one.mpr fun _ hx _ hy =>
      hg ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) (by decide)
  obtain ⟨g,hg,hg'⟩ := Nat.find_spec he
  exact ⟨g,hg,fun f hf => hg'.trans_le (Nat.find_min' he ⟨f,hf,rfl⟩)⟩

namespace Pairing
variable {W : Type*} [Fintype W]

lemma by_perfect {H : SimpleGraph W} {M : H.Subgraph} (h : M.IsPerfectMatching) :
    ∃ (c : W → ℕ) (p : W → W), (∀ x, H.Adj x (p x)) ∧
      (∀ x y, c x = c y → x ≠ y → y = p x) ∧ 2*(univ.image c).card ≤ Fintype.card W := by
  have hm := Subgraph.isPerfectMatching_iff.mp h
  let p := fun x => (hm x).choose
  have hp (x : W) : M.Adj x (p x) := (hm x).choose_spec.1
  have he (x : W) : p (p x) = x := ((hm (p x)).choose_spec.2 x (hp x).symm).symm
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Sym2 W)
  let c (x : W) := f s(x,p x)
  refine ⟨c,p,fun x => M.adj_sub (hp x),?_,?_⟩
  · intro x y hc hn
    exact ((Sym2.eq_iff.mp (hf hc)).resolve_left (fun hs => hn hs.1)).2.symm
  · have ht := two_preimages univ (univ.image c) c (by
      intro j hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hj
      refine ⟨x,mem_univ _,p x,mem_univ _,(M.adj_sub (hp x)).ne,rfl,?_⟩
      dsimp [c]
      rw [he,Sym2.eq_swap])
    unfold sz at ht
    rw [card_univ] at ht
    exact_mod_cast ht

variable (R : I → I → Prop) (A : Finset I) (n : ℕ)

/-- All padding vertices are adjacent to everyone else. -/
def allowed : (↥A ⊕ Fin n) → (↥A ⊕ Fin n) → Prop
  | .inl x, .inl y => ¬R x y
  | _, _ => True

def padded := SimpleGraph.fromRel (allowed R A n)

variable {R A n}

lemma perfect_groups (hs : ∀ x y, R x y → R y x) {M : (padded R A n).Subgraph}
    (h : M.IsPerfectMatching) :
    ∃ g, Groups R A g ∧ 2*(A.image g).card ≤ A.card + n := by
  obtain ⟨c,p,hc,hp,hn⟩ := by_perfect h
  let g (x : I) : ℕ := if hx : x ∈ A then c (.inl ⟨x,hx⟩) else 0
  have he (x : I) (hx : x ∈ A) : g x = c (.inl ⟨x,hx⟩) := by simp [g,hx]
  have match_eq (x : I) (hx : x ∈ A) (y : I) (hy : y ∈ A) (hh : g x = g y)
      (hxy : x ≠ y) : Sum.inl (⟨y,hy⟩ : ↥A) = p (.inl ⟨x,hx⟩) :=
    hp _ _ ((he _ hx).symm.trans (hh.trans (he _ hy))) (by simp [hxy])
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro j
    let T := A.filter fun x => g x = j
    by_cases hT : T.Nonempty
    · obtain ⟨x,hx⟩ := hT
      obtain ⟨hxA,hxj⟩ := mem_filter.mp hx
      have hu : ∀ y, ∀ hyt : y ∈ T.erase x, Sum.inl (⟨y,(mem_filter.mp (mem_erase.mp hyt).2).1⟩ : ↥A) =
          p (.inl ⟨x,hxA⟩) := by
        intro y hy
        obtain ⟨hne,hym⟩ := mem_erase.mp hy
        obtain ⟨hyA,hyj⟩ := mem_filter.mp hym
        exact match_eq x hxA y hyA (hxj.trans hyj.symm) hne.symm
      have ht : (T.erase x).card ≤ 1 := card_le_one.mpr fun y hy z hz =>
        congrArg Subtype.val (Sum.inl.inj ((hu y hy).trans (hu z hz).symm))
      have hk := card_erase_add_one hx
      change T.card ≤ 2
      omega
    · change T.card ≤ 2
      simp [not_nonempty_iff_eq_empty.mp hT]
  · intro x hx y hy hne hR hg
    have ha := hc (.inl ⟨x,hx⟩)
    rw [← match_eq _ hx _ hy hg hne,padded,fromRel_adj] at ha
    exact ha.2.elim (fun hn => hn hR) (fun hn => hn (hs _ _ hR))
  · have hsub : A.image g ⊆ univ.image c := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨.inl ⟨x,hx⟩,mem_univ _,(he _ hx).symm⟩
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hn
    exact (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans hn

end Pairing
end
end Diamond

/-! Odd components in the remaining compatibility graph. The set L of
universal conflicts includes one vertex for each singleton component. -/
namespace Diamond.Pairing
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {I W : Type*} [Fintype W]

def Barrier (R : I → I → Prop) (A : Finset I) (k : ℕ) : Prop :=
  ∃ (B L : Finset I) (o : ℕ), B ⊆ A ∧ L ⊆ B ∧
    (∀ x ∈ L, ∀ y ∈ B, R x y) ∧
    3 ≤ o ∧ 2*k ≤ o+B.card ∧ o ≤ B.card ∧ 3*o ≤ B.card + 2*L.card ∧
    ∀ U : ℝ, (∀ x ∈ B, sz (B.filter (R x)) ≤ U) →
      (o:ℝ)*(sz B + 1 - U) ≤ sz B

lemma odd_sum (H : SimpleGraph W) :
    (∑ c ∈ H.oddComponents.toFinset, c.supp.ncard) ≤ Fintype.card W := by
  let _ := Fintype.ofFinite H.ConnectedComponent
  rw [← Nat.card_eq_fintype_card, ← H.sum_connectedComponent_ncard_supp]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

omit [Fintype W] in
lemma odd_aux (H : SimpleGraph W) (c : H.ConnectedComponent) (hc : c ∈ H.oddComponents) :
    1 ≤ c.supp.ncard ∧ (c.supp.ncard = 1 ∨ 3 ≤ c.supp.ncard) := by
  have h : Odd c.supp.ncard := hc
  rw [Nat.odd_iff] at h
  omega

lemma odd_card (H : SimpleGraph W) :
    H.oddComponents.ncard ≤ Fintype.card W := by
  rw [Set.ncard_eq_toFinset_card']
  apply le_trans _ (odd_sum H)
  simpa using sum_le_sum (s := H.oddComponents.toFinset)
    (f := fun _ => (1:ℕ)) (g := fun c => c.supp.ncard)
    (fun c hc => (odd_aux H c (Set.mem_toFinset.mp hc)).1)

variable {R : I → I → Prop} {A : Finset I} {k : ℕ}

lemma singletons (H : SimpleGraph W) (j : W → I) (hj : Function.Injective j)
    (hadj : ∀ x y, ¬R (j x) (j y) → H.Adj x y)
    (B : Finset I) (hb : B = univ.image j) :
    3*H.oddComponents.ncard ≤ Fintype.card W + 2*(B.filter (fun x => ∀ y ∈ B, R x y)).card := by
  let C := H.oddComponents.toFinset
  let S := C.filter fun c => c.supp.ncard = 1
  let L := B.filter (fun x => ∀ y ∈ B, R x y)
  choose f hf using (fun c : H.ConnectedComponent => c.nonempty_supp)
  have hm : S.card ≤ L.card := by
    apply card_le_card_of_injOn (fun c => j (f c))
    · intro c hc
      have hs := (mem_filter.mp hc).2
      refine mem_filter.mpr ⟨by rw [hb]; exact mem_image_of_mem j (mem_univ _),?_⟩
      intro y hy
      rw [hb] at hy
      obtain ⟨w,_,rfl⟩ := mem_image.mp hy
      by_contra hn
      have h : H.Adj (f c) w := hadj _ _ hn
      have hu := ((Set.ncard_le_one (Set.toFinite _)).mp hs.le) _ (hf c) _ ((c.mem_supp_congr_adj h).mp (hf c))
      exact h.ne hu
    · intro c _ d _ he
      have h := hj he
      exact (ConnectedComponent.eq_of_common_vertex (hf c) (by rw [h]; exact hf d))
  have hs : ∀ c ∈ C, 3 ≤ c.supp.ncard + 2 * (if c.supp.ncard = 1 then 1 else 0) := by
    intro c hc
    rcases (odd_aux H c (Set.mem_toFinset.mp hc)).2 with he|he
    · simp [he]
    · omega
  have ht := sum_le_sum hs
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at ht
  rw [Set.ncard_eq_toFinset_card']
  change 3*C.card ≤ _ + 2*L.card
  have hh : (∑ c ∈ C, c.supp.ncard) ≤ Fintype.card W := odd_sum H
  change C.card*3 ≤ (∑ c ∈ C, c.supp.ncard)+2*S.card at ht
  omega

lemma odd_bound (H : SimpleGraph W) (j : W → I) (hj : Function.Injective j)
    (hadj : ∀ x y, ¬R (j x) (j y) → H.Adj x y)
    (B : Finset I) (hb : B = univ.image j)
    (U : ℝ) (hu : ∀ x ∈ B, sz (B.filter (R x)) ≤ U) :
    (H.oddComponents.ncard:ℝ) * (sz B + 1 - U) ≤ sz B := by
  have hc : ∀ c ∈ H.oddComponents.toFinset, sz B + 1 - U ≤ (c.supp.ncard : ℝ) := by
    intro c _
    obtain ⟨x,hx⟩ := c.nonempty_supp
    let P := B.filter (R (j x))
    let T := c.supp.toFinset.image j
    have hxB : j x ∈ B := by rw [hb]; exact mem_image_of_mem _ (mem_univ _)
    have hs : B ⊆ P ∪ T := by
      intro y hy
      by_cases he : R (j x) y
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hy,he⟩))
      rw [hb] at hy
      obtain ⟨w,_,rfl⟩ := mem_image.mp hy
      exact mem_union.mpr (.inr (mem_image_of_mem _ (Set.mem_toFinset.mpr
        ((c.mem_supp_congr_adj (hadj _ _ he)).mp hx))))
    have hx1 : j x ∈ P ∩ T := mem_inter.mpr
      ⟨mem_filter.mpr ⟨hxB,by by_contra hn; exact (hadj _ _ hn).ne rfl⟩,
        mem_image_of_mem _ (Set.mem_toFinset.mpr hx)⟩
    have ht : sz T = (c.supp.ncard:ℝ) := by
      unfold T
      rw [Set.ncard_eq_toFinset_card',sz,card_image_of_injective _ hj]
    have hp : sz P ≤ U := hu _ hxB
    linarith only [hp,ht,one_le_sz hx1,sz_le hs,sz_union_inter P T]
  have hh := sum_lower hc
  have he : (∑ c ∈ H.oddComponents.toFinset, (c.supp.ncard : ℝ)) ≤ sz B := by
    rw [hb,sz,card_image_of_injective _ hj,card_univ]
    exact_mod_cast odd_sum H
  rw [Set.ncard_eq_toFinset_card']
  exact hh.trans he

lemma obstruction (H : SimpleGraph W) (j : W → I) (hj : Function.Injective j)
    (ha : ∀ x, j x ∈ A) (hadj : ∀ x y, ¬R (j x) (j y) → H.Adj x y)
    (h3 : 3 ≤ H.oddComponents.ncard) (ho : 2*k ≤ H.oddComponents.ncard+Nat.card W) :
    Barrier R A k := by
  let B := univ.image j
  have hb : B.card = Fintype.card W := by unfold B; rw [card_image_of_injective _ hj,card_univ]
  refine ⟨B,B.filter (fun x => ∀ y ∈ B, R x y),H.oddComponents.ncard, ?_,filter_subset _ _,
    fun _ hx => (mem_filter.mp hx).2,h3, ?_, ?_, ?_,odd_bound H j hj hadj B rfl⟩
  · exact image_subset_iff.mpr (fun x _ => ha x)
  · rwa [hb,← Nat.card_eq_fintype_card]
  · rw [hb]; exact odd_card H
  · rw [hb]
    exact singletons H j hj hadj B rfl

end
end Diamond.Pairing

/-! Deriving the needed matching obstruction from Mathlib's Tutte theorem. -/
namespace Diamond.Pairing
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type*}

def rem (H : SimpleGraph W) (D : Set W) := (⊤ : H.Subgraph).deleteVerts D

lemma rem_adj {H : SimpleGraph W} {D : Set W} {x y : (rem H D).verts}
    (h : H.Adj x.val y.val) : (rem H D).coe.Adj x y := by
  rw [Subgraph.coe_adj]
  apply Subgraph.deleteVerts_adj.mpr
  exact ⟨x.property.1,x.property.2,y.property.1,y.property.2,Subgraph.top_adj.mpr h⟩

lemma parity [Fintype W] (H : SimpleGraph W) {D : Set W} {k : ℕ}
    (hbad : H.IsTutteViolator D) (he : Nat.card W + 2 = 2*k) :
    D.ncard+2 ≤ (rem H D).coe.oddComponents.ncard ∧
      2*k ≤ (rem H D).coe.oddComponents.ncard + Nat.card (rem H D).verts := by
  have hh := odd_ncard_oddComponents (rem H D).coe
  simp only [Nat.odd_iff] at hh
  have h1 : Nat.card (rem H D).verts + D.ncard = Nat.card W := by
    rw [Nat.card_coe_set_eq]
    have hm : (rem H D).verts = Dᶜ := by
      ext w
      exact ⟨fun h => h.2,fun h => ⟨Set.mem_univ _,h⟩⟩
    rw [hm,Set.ncard_compl_add_ncard]
  change D.ncard < (rem H D).coe.oddComponents.ncard at hbad
  omega

lemma one_odd [Fintype W] {H : SimpleGraph W} (w : W) (hw : ∀ v, w ≠ v → H.Adj w v) :
    H.oddComponents.ncard ≤ 1 := by
  have h : ∀ c : H.ConnectedComponent, H.connectedComponentMk w = c := by
    intro c
    obtain ⟨v,hv⟩ := c.nonempty_supp
    by_cases he : w = v
    · subst v; exact hv
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj (hw v he)).trans hv
  exact (Set.ncard_le_one (Set.toFinite _)).mpr fun c _ d _ => (h c).symm.trans (h d)

variable {R : I → I → Prop} {A : Finset I} {n k : ℕ}

lemma deleted {D : Set (↥A ⊕ Fin n)}
    (ho : 2 ≤ (rem (padded R A n) D).coe.oddComponents.ncard) :
    ∀ x : Fin n, Sum.inr x ∈ D := by
  intro x
  by_contra hn
  let w : (rem (padded R A n) D).verts := ⟨.inr x,Set.mem_univ _,hn⟩
  have hu : ∀ v, w ≠ v → (rem (padded R A n) D).coe.Adj w v := by
    intro v hv
    apply rem_adj
    rw [padded,fromRel_adj]
    exact ⟨fun h => hv (Subtype.ext h),Or.inl (by cases v.val <;> trivial)⟩
  have hi := one_odd w hu
  omega

lemma tutte_barrier (hs : ∀ x y, R x y → R y x)
    (href : ∀ x ∈ A, R x x)
    (hsize : A.card + 2 < 2*k) (hmin : ∀ g, Groups R A g → k ≤ (A.image g).card) :
    Barrier R A k := by
  let n := 2*k-2-A.card
  have hn : 0 < n := by unfold n; omega
  let H := padded R A n
  have hcard : Nat.card (↥A ⊕ Fin n)+2 = 2*k := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
    omega
  have no : ∀ M : H.Subgraph, ¬ M.IsPerfectMatching := by
    intro M hm
    obtain ⟨g,hg,hg'⟩ := perfect_groups hs hm
    have hmg := hmin g hg
    unfold n at hg'
    omega
  obtain ⟨D,hD⟩ := exists_isTutteViolator no (by rw [Nat.even_iff]; omega)
  obtain ⟨h1,h2⟩ := parity H hD hcard
  have hd := deleted (R := R) (D := D)
    (show 2 ≤ (rem H D).coe.oddComponents.ncard by omega)
  have he : D.Nonempty := ⟨_,hd ⟨0,hn⟩⟩
  have he' := (Set.ncard_pos (Set.toFinite D)).mpr he
  have hr : ∀ x : (rem H D).verts, ∃ y : ↥A, x.val = .inl y := by
    intro x
    have hx : x.val ∉ D := x.property.2
    cases heq : x.val with
    | inl y => exact ⟨y,rfl⟩
    | inr z => exact False.elim (hx (heq.symm ▸ hd z))
  choose j hj using hr
  apply obstruction (rem H D).coe (fun x => (j x).val) _ (fun x => (j x).property) _
    (by omega) h2
  · intro x y hxy
    apply Subtype.ext
    rw [hj x,hj y,Subtype.ext hxy]
  · intro x y hxy
    apply rem_adj
    rw [hj x,hj y]
    dsimp only [H,padded]
    rw [fromRel_adj]
    exact ⟨by intro he; exact hxy (by rw [Sum.inl.inj he]; exact href _ (j y).property),Or.inl hxy⟩

end
end Diamond.Pairing

/-! A list extension criterion for groupings. If greedy assignment fails,
some nonempty subfamily is expensive both pointwise and in total. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section

variable {I : Type*}

def Coloring (R : I → I → Prop) (A : Finset I) (k : ℕ) (c : I → ℕ) : Prop :=
  (∀ x ∈ A, c x < k) ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y → c x ≠ c y

def ListColorable (R : I → I → Prop) (A : Finset I) (k : ℕ) (bad : I → Finset ℕ) : Prop :=
  ∃ c, Coloring R A k c ∧ ∀ x ∈ A, c x ∉ bad x

lemma greedy (A : Finset I) (bad : I → Finset ℕ) (k : ℕ)
    (h : ∀ T ⊆ A, T.Nonempty → ∃ j ∈ T, (bad j).card + T.card ≤ k) :
    ∃ c : I → ℕ, (∀ j ∈ A, c j < k ∧ c j ∉ bad j) ∧ Set.InjOn c A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨j,hj,hb⟩ := h A Subset.rfl ha
      obtain ⟨c,hc,hi⟩ := ih (A.erase j) (erase_ssubset hj)
        (fun T ht => h T (ht.trans (erase_subset _ _)))
      have hlt : (bad j ∪ (A.erase j).image c).card < (range k).card := by
        have h1 := card_union_le (bad j) ((A.erase j).image c)
        have h2 : ((A.erase j).image c).card ≤ (A.erase j).card := card_image_le
        rw [card_range]
        have h3 := card_erase_add_one hj
        omega
      obtain ⟨d,hd,hne⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hd' : ∀ x ∈ A.erase j, d ≠ c x := fun x hx he =>
        hne (mem_union_right _ (mem_image.mpr ⟨x,hx,he.symm⟩))
      refine ⟨fun x => if x = j then d else c x, ?_, ?_⟩
      · intro x hx
        by_cases he : x = j
        · subst x
          simp only [ite_true]
          exact ⟨mem_range.mp hd,fun hh => hne (mem_union_left _ hh)⟩
        · simp only [ite_eq_right he]
          exact hc x (mem_erase.mpr ⟨he,hx⟩)
      · intro x hx y hy he
        change x ∈ A at hx
        change y ∈ A at hy
        dsimp only at he
        split_ifs at he with h1 h2 h2
        · exact h1.trans h2.symm
        · exact (hd' y (mem_erase.mpr ⟨h2,hy⟩) he).elim
        · exact (hd' x (mem_erase.mpr ⟨h1,hx⟩) he.symm).elim
        · exact hi (mem_erase.mpr ⟨h1,hx⟩) (mem_erase.mpr ⟨h2,hy⟩) he
    · rw [not_nonempty_iff_eq_empty.mp ha]
      exact ⟨fun _ => 0,by simp⟩

variable {R : I → I → Prop} {A : Finset I} {k : ℕ} {g : I → ℕ}

def forbidden (A : Finset I) (g : I → ℕ) (bad : I → Finset ℕ) (j : ℕ) :=
  (A.filter fun x => g x = j).biUnion bad

lemma Groups.assign (h : Groups R A g) (bad : I → Finset ℕ)
    (ha : ∀ T ⊆ A.image g, T.Nonempty → ∃ j ∈ T, (forbidden A g bad j).card + T.card ≤ k) :
    ListColorable R A k bad := by
  obtain ⟨c,hc,hi⟩ := greedy _ _ _ ha
  refine ⟨fun x => c (g x), ⟨fun x hx => (hc _ (mem_image_of_mem _ hx)).1, ?_⟩, ?_⟩
  · exact fun x hx y hy hne hr he => h.sep x hx y hy hne hr
      (hi (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he)
  · exact fun x hx he => (hc _ (mem_image_of_mem _ hx)).2
      (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,he⟩)

lemma Groups.expensive (h : Groups R A g) {bad : I → Finset ℕ} {p : ℝ}
    (cost : I → ℝ) (hcost : ∀ x ∈ A, sz (bad x) ≤ cost x)
    (hp : 0 ≤ p) (hcap : ∀ x ∈ A, cost x ≤ p)
    (hno : ¬ListColorable R A k bad) :
    ∃ t : ℝ, 0 < t ∧ t ≤ sz (A.image g) ∧ (k:ℝ)+1 ≤ t + 2*p ∧
      t*((k:ℝ)+1-t) ≤ ∑ x ∈ A, cost x := by
  have hh := mt (h.assign bad (k := k)) hno
  push Not at hh
  obtain ⟨T,hT,ht,hb⟩ := hh
  have he (j : ℕ) (hj : j ∈ T) : (k:ℝ)+1-sz T ≤
      ∑ x ∈ A with g x = j, cost x := by
    have hj' : k+1 ≤ (forbidden A g bad j).card + T.card := hb j hj
    have hr : (k:ℝ)+1 ≤ sz (forbidden A g bad j) + sz T := by unfold sz; exact_mod_cast hj'
    have hs : sz (forbidden A g bad j) ≤ ∑ x ∈ A with g x = j, sz (bad x) := by
      unfold sz forbidden
      exact_mod_cast (card_biUnion_le (s := A.filter fun x => g x = j) (t := bad))
    exact (show (k:ℝ)+1-sz T ≤ sz (forbidden A g bad j) by linarith only [hr]).trans
      (hs.trans (sum_le_sum fun x hx => hcost x (mem_filter.mp hx).1))
  refine ⟨sz T,sz_pos ht,sz_le hT,?_,?_⟩
  · obtain ⟨j,hj⟩ := ht
    have hu : (k:ℝ)+1-sz T ≤ sz (A.filter fun x => g x = j)*p :=
      (he j hj).trans (sum_upper fun x hx => hcap x (mem_filter.mp hx).1)
    have hl : sz (A.filter fun x => g x = j) ≤ 2 := by unfold sz; exact_mod_cast h.small j
    linarith only [hu,mul_le_mul_of_nonneg_right hl hp]
  · have hall := sum_fiberwise_of_maps_to (s := A) (t := A.image g) (g := g)
      (fun _ hx => mem_image_of_mem _ hx) cost
    rw [← hall]
    exact (sum_lower he).trans (sum_le_sum_of_subset_of_nonneg hT
      (fun _ _ _ => sum_nonneg fun x hx =>
        (sz_nn _).trans (hcost x (mem_filter.mp hx).1)))

end
end Diamond

/-! The defect in the grouping number forces a dense family of universal
edges. This is where the size bound and the matching theorem meet. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section

lemma odd_multiple {o m U a : ℝ} (hmo : o*(m+1-U) ≤ m)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (h : a ≤ o) : a*(m+1-U) ≤ m := by
  rcases le_total 0 (m+1-U) with hp|hp
  · exact (mul_le_mul_of_nonneg_right h hp).trans hmo
  · exact (mul_nonpos_of_nonneg_of_nonpos ha hp).trans hm

lemma many_singletons {k o : ℕ} {d K m l : ℝ}
    (hd : 4 ≤ d) (hK : 2*K = (d+1)*d) (hk : K-d^2/80+1 ≤ (k:ℝ))
    (hm : 0 ≤ m) (h3 : 3 ≤ o) (h2 : 2*(k:ℝ) ≤ o+m)
    (hl : 3*(o:ℝ) ≤ m+2*l) (hu : (o:ℝ)*(m+1-(K+d^2/16)) ≤ m) :
    0 < l ∧ 2*(K-l) ≤ 4*(m-K)+6*(K-k) := by
  have hu3 := odd_multiple hu hm (by norm_num : (0:ℝ) ≤ 3)
    (by exact_mod_cast h3)
  have h5 : 5 ≤ o := by
    have he : (4:ℝ) < o := by
      linarith only [hd,hK,hk,h2,hu3,sq_nonneg (d-4)]
    have hn : 4 < o := by exact_mod_cast he
    omega
  have hu5 := odd_multiple hu hm (by norm_num : (0:ℝ) ≤ 5) (by exact_mod_cast h5)
  constructor
  · linarith only [hK,hk,h2,hl,hu5,hd,sq_nonneg d]
  · linarith only [h2,hl]

variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u : V} {k : ℕ}

/-- A grouping into k groups leaves little room if even one group costs
more than K-k. We use the integer form of the resulting bound. -/
def Tight (G : Host V) (k : ℕ) := G.K - G.d^2/80 + 1 ≤ (k:ℝ)

lemma Root.barrier (h : G.Root F u) (hk : G.Tight k)
    (hmin : ∀ g, Groups G.sees (block F u) g → k ≤ ((block F u).image g).card) :
    ∃ B L, B ⊆ block F u ∧ G.Dense B L (G.K-k) := by
  have hs : (block F u).card + 2 < 2*k := by
    have ht := h.matching_room
    unfold Tight at hk
    unfold sz at ht
    exact_mod_cast (show ((block F u).card : ℝ)+2 < 2*(k:ℝ) by linarith)
  have hv := h.ok.sub (block_sub F u)
  obtain ⟨B,L,o,hB,hL,hsee,h3,h2,_,hl,hu⟩ := Pairing.tutte_barrier (R := G.sees)
    (fun _ _ => G.sees_sym) (fun _ => hv.refl) hs hmin
  have hb := hv.sub hB
  have he : ∀ e ∈ B, sz (B.filter (G.sees e)) ≤ G.K+G.d^2/16 := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact hb.global_bound he
  have hK : 2*G.K = (G.d+1)*G.d := G.two_K
  obtain ⟨hn,hm⟩ := many_singletons (k := k) (l := sz L) h.four hK hk (sz_nn B) h3
    (by unfold sz; exact_mod_cast h2) (by unfold sz; exact_mod_cast hl) (hu _ he)
  have hne : L.Nonempty := by
    by_contra! hh
    rw [hh,sz_empty] at hn
    exact lt_irrefl _ hn
  exact ⟨B,L,hB,hb,hL,hne,hsee,h.four,by unfold Tight at hk; linarith,hm⟩

theorem Root.spare (h : G.Root F u) (hk : G.Tight k)
    (hmin : ∀ g, Groups G.sees (block F u) g → k ≤ ((block F u).image g).card) :
    0 < G.K-k ∧ (∑ e ∈ block F u, sz (G.closed (F \ block F u) e)) ≤ 4/5*(G.K-k)*G.K := by
  obtain ⟨B,L,hB,hd⟩ := h.barrier hk hmin
  exact ⟨hd.strict h.toCore (hB.trans (block_sub F u)),hd.total h.toCore hB⟩

end
end Diamond.Host

/-! The list extension for a selected component. We prove the arbitrary
one-forbidden-color version as well as the total-omissions version. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V} {u : V}

lemma affordable {K d k t : ℝ} (hk : 2*K = (d+1)*d) (hd : 0 < d)
    (hb : 0 < K-k) (ht : 0 < t) (ht' : t ≤ k)
    (hlo : K+1 ≤ t+2*(d^2/160)) : 4/5*(K-k)*K < t*(K+1-t) := by
  have hx : 4/5*K ≤ t := by linarith only [hk,hd,hlo,sq_nonneg d]
  linarith only [mul_le_mul_of_nonneg_right hx hb.le,
    mul_le_mul_of_nonneg_left ht' ht.le,ht]

/-- The forbidden sets can be arbitrary, subject only to the per-edge
cardinality bound by the actual number of outside conflicts. -/
theorem Root.lists (h : G.Root F u) (bad : Sym2 V → Finset ℕ)
    (hb : ∀ e ∈ block F u, sz (bad e) ≤ sz (G.closed (F \ block F u) e)) :
    ListColorable G.sees (block F u) G.pal bad := by
  obtain ⟨g,hg,hm⟩ := min_groups G.sees (block F u)
  by_contra hn
  obtain ⟨t,ht,ht',hlo,hs⟩ := hg.expensive (fun e => sz (G.closed (F \ block F u) e))
    hb (by positivity : 0 ≤ G.d^2/160) (fun _ he => (h.exterior he).le) hn
  rw [cast_pal] at hlo hs
  have hk : G.Tight ((block F u).image g).card := by
    unfold Tight
    unfold sz at ht'
    linarith only [hlo,ht']
  obtain ⟨hp,hq⟩ := h.spare hk hm
  exact (not_lt_of_ge (hs.trans hq)) (affordable G.two_K h.pos hp ht ht' hlo)

/-- With d ≥ 13 each edge can be forbidden one arbitrary color from the
K-color palette, independently even of its outside conflicts. -/
theorem Root.one_omission (h : G.Root F u) (hd : 13 ≤ G.d) (bad : Sym2 V → Finset ℕ)
    (hb : ∀ e ∈ block F u, (bad e).card ≤ 1) :
    ListColorable G.sees (block F u) G.pal bad := by
  obtain ⟨g,hg,hm⟩ := min_groups G.sees (block F u)
  have hp : sz ((block F u).image g) < G.K := by
    by_contra! he
    have hk : G.Tight ((block F u).image g).card := by
      unfold Tight
      unfold sz at he
      linarith only [he, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13) hd 2]
    have h1 := (h.spare hk hm).1
    unfold sz at he
    linarith only [he,h1]
  have hk : sz ((block F u).image g) + 1 ≤ G.K := by
    rw [← cast_pal] at hp ⊢
    unfold sz at *
    have hn : ((block F u).image g).card < G.pal := by exact_mod_cast hp
    exact_mod_cast hn
  by_contra hn
  obtain ⟨t,ht,ht',hlo,hs⟩ := hg.expensive (fun _ => 1)
    (fun e he => by unfold sz; exact_mod_cast hb e he)
    zero_le_one (fun _ _ => le_rfl) hn
  rw [cast_pal] at hlo hs
  rw [sz_sum_const,mul_one] at hs
  have he : 2 ≤ G.K+1-t := by linarith
  linarith only [hs,hlo,h.matching_room,mul_le_mul_of_nonneg_left he ht.le,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13) hd 2]

/-- The list coloring can be combined with an arbitrary coloring of the rest. -/
theorem Root.extend (h : G.Root F u) {c : Sym2 V → ℕ}
    (hc : Coloring G.sees (F \ block F u) G.pal c) :
    ∃ f, Coloring G.sees F G.pal f ∧ ∀ e ∈ F \ block F u, f e = c e := by
  let bad (e : Sym2 V) := (G.closed (F \ block F u) e).image c
  have hb (e : Sym2 V) (_he : e ∈ block F u) : sz (bad e) ≤ sz (G.closed (F \ block F u) e) := by
    unfold sz bad
    exact_mod_cast card_image_le
  obtain ⟨f,hf,ha⟩ := h.lists bad hb
  have hcross (e : Sym2 V) (he : e ∈ block F u) (j : Sym2 V)
      (hj : j ∈ F \ block F u) (hs : G.sees e j) : f e ≠ c j := fun heq =>
    ha e he (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hs⟩,heq.symm⟩)
  refine ⟨fun e => if e ∈ block F u then f e else c e,⟨?_,?_⟩,
    fun e he => ite_eq_right (mem_sdiff.mp he).2⟩
  · intro e he
    dsimp only
    split
    · exact hf.1 _ ‹_›
    · exact hc.1 _ (mem_sdiff.mpr ⟨he,‹_›⟩)
  · intro e he j hj ne hs
    dsimp only
    split_ifs with h1 h2 h2
    · exact hf.2 _ h1 _ h2 ne hs
    · exact hcross _ h1 _ (mem_sdiff.mpr ⟨hj,h2⟩) hs
    · exact (hcross _ h2 _ (mem_sdiff.mpr ⟨he,h1⟩) (G.sees_sym hs)).symm
    · exact hc.2 _ (mem_sdiff.mpr ⟨he,h1⟩) _ (mem_sdiff.mpr ⟨hj,h2⟩) ne hs

end
end Diamond.Host

/-! Coloring every selection in a regular host, by minimality. -/
namespace Diamond.Host
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V}

omit [Fintype V] in
lemma Valid.extend_one (h : G.Valid F) {e : Sym2 V} (he : e ∈ F)
    (hl : (G.closed F e).card ≤ G.pal) {c : Sym2 V → ℕ}
    (hc : Coloring G.sees (F.erase e) G.pal c) : ∃ f, Coloring G.sees F G.pal f := by
  have hce : e ∈ G.closed F e := mem_filter.mpr ⟨he,h.refl he⟩
  have ht : (((G.closed F e).erase e).image c).card < (range G.pal).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le ((card_erase_lt_of_mem hce).trans_le hl)
  obtain ⟨d,hd,hne⟩ := exists_mem_notMem_of_card_lt_card ht
  have hm (x : Sym2 V) (hx : x ∈ F) (hn : x ≠ e) (hs : G.sees e x) :
      d ≠ c x := fun h1 =>
    hne (mem_image.mpr ⟨x,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hx,hs⟩⟩,h1.symm⟩)
  refine ⟨fun x => if x = e then d else c x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact mem_range.mp hd
    · exact hc.1 _ (mem_erase.mpr ⟨‹_›,hx⟩)
  · intro x hx y hy hn hs
    dsimp only
    split_ifs with h1 h2 h2
    · exact (hn (h1.trans h2.symm)).elim
    · subst x; exact hm y hy h2 hs
    · subst y; exact (hm x hx h1 (G.sees_sym hs)).symm
    · exact hc.2 _ (mem_erase.mpr ⟨h1,hx⟩) _ (mem_erase.mpr ⟨h2,hy⟩) hn hs

/-- Induct on the selected set, removing one low-count edge or the whole
component at a vertex of largest selected degree. -/
theorem color (h : G.Valid F) : ∃ f, Coloring G.sees F G.pal f := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · by_cases low : ∃ e ∈ F, (G.closed F e).card ≤ G.pal
      · obtain ⟨e,he,hl⟩ := low
        obtain ⟨c,hc⟩ := ih (F.erase e) (erase_ssubset he) (h.sub (erase_subset _ _))
        exact h.extend_one he hl hc
      · push Not at low
        have core : G.Core F := by
          refine ⟨h, fun u v he => ?_⟩
          rw [← G.cast_pal,Host.h,sz]
          exact_mod_cast (show G.pal+1 ≤ (G.closed F s(u,v)).card from low _ he)
        obtain ⟨u,hr⟩ := core.exists_root hn
        have hs : F \ block F u ⊂ F := by
          obtain ⟨v,e⟩ := hr.edge
          exact ⟨sdiff_subset,fun he => (mem_sdiff.mp (he e)).2
            (mem_block.mpr ⟨e,root_mem _ _⟩)⟩
        obtain ⟨c,hc⟩ := ih _ hs (h.sub hs.1)
        obtain ⟨f,hf,_⟩ := hr.extend hc
        exact ⟨f,hf⟩
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => 0,by simp [Coloring]⟩

def edges (G : Host V) : Edges V :=
  univ.filter fun e => ∃ a b, e = s(a,b) ∧ a ≠ b ∧ b ∈ G.S a

lemma mem_edges {a b : V} : s(a,b) ∈ G.edges ↔ a ≠ b ∧ b ∈ G.S a := by
  constructor
  · intro he
    obtain ⟨x,y,he,hx,hy⟩ := (mem_filter.mp he).2
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hx.symm,(G.sym _ _).mp hy⟩
  · exact fun h => mem_filter.mpr ⟨mem_univ _,a,b,rfl,h⟩

theorem regular (G : Host V) : ∃ f, Coloring G.sees G.edges G.pal f :=
  color (fun _ _ => mem_edges.mp)

end
end Diamond.Host

/-! Completion of a finite graph to a finite regular graph of the same
maximum degree by iterated doubling, retaining an induced copy. -/
namespace Diamond
open Finset
open scoped Classical
noncomputable section
universe u
variable {V : Type u}

def double (d : ℕ) (S : V → Finset V) (x : V × Bool) : Finset (V × Bool) :=
  let T := (S x.1).image (fun y => (y,x.2))
  if (S x.1).card < d+1 then insert (x.1,!x.2) T else T

lemma double_mem (d : ℕ) (S : V → Finset V) (x y : V) (b c : Bool) :
    (y,c) ∈ double d S (x,b) ↔
      (y ∈ S x ∧ c = b) ∨ (x = y ∧ c ≠ b ∧ (S x).card < d+1) := by
  unfold double
  dsimp only
  split <;> cases b <;> cases c <;> simp_all [eq_comm] <;> grind

lemma double_size (d : ℕ) (S : V → Finset V) (x : V) (b : Bool) :
    (double d S (x,b)).card =
      if (S x).card < d+1 then (S x).card + 1 else (S x).card := by
  have he : Function.Injective (fun y : V => (y,b)) := fun _ _ h => (Prod.mk.inj h).1
  have hn : (x,!b) ∉ (S x).image (fun y => (y,b)) := by cases b <;> simp
  unfold double
  dsimp only
  split <;> simp only [card_insert_of_notMem hn,card_image_of_injective _ he]

lemma double_sym (d : ℕ) (S : V → Finset V) (hs : Sym S) : Sym (double d S) := by
  rintro ⟨x,b⟩ ⟨y,c⟩
  rw [double_mem,double_mem]
  have hm := hs x y
  grind

theorem complete_aux (d r : ℕ) :
    ∀ {V : Type u} [Fintype V] (S : V → Finset V),
    (∀ x, x ∈ S x) → Sym S → (∀ x, (S x).card ≤ d+1) →
    (∀ x, d+1 ≤ (S x).card + r) →
    ∃ (W : Type u) (_ : Fintype W) (G : Host W) (i : V → W), G.n = d ∧
      Function.Injective i ∧ ∀ x y, i y ∈ G.S (i x) ↔ y ∈ S x := by
  induction r with
  | zero =>
    intro V inst S hr hs h1 h2
    exact ⟨V,inst,⟨d,S,hr,hs,fun x => Nat.le_antisymm (h1 x) (h2 x)⟩,id,rfl,
      Function.injective_id,fun _ _ => Iff.rfl⟩
  | succ r ih =>
    intro V inst S hr hs h1 h2
    have self : ∀ x, x ∈ double d S x := by
      rintro ⟨x,b⟩
      exact (double_mem _ _ _ _ _ _).mpr (Or.inl ⟨hr x,rfl⟩)
    have h1' : ∀ x, (double d S x).card ≤ d+1 := by
      rintro ⟨x,b⟩
      have := h1 x
      rw [double_size]
      split <;> omega
    have h2' : ∀ x, d+1 ≤ (double d S x).card + r := by
      rintro ⟨x,b⟩
      have := h2 x
      rw [double_size]
      split <;> omega
    obtain ⟨W,fw,G,i,hd,hi,he⟩ := ih _ self (double_sym d S hs) h1' h2'
    refine ⟨W,fw,G,fun x => i (x,false),hd,fun _ _ h => (Prod.mk.inj (hi h)).1,?_⟩
    intro x y
    rw [he,double_mem]
    simp

theorem complete [Fintype V] (d : ℕ) (S : V → Finset V)
    (hr : ∀ x, x ∈ S x) (hs : Sym S) (h1 : ∀ x, (S x).card ≤ d+1) :
    ∃ (W : Type u) (_ : Fintype W) (G : Host W) (i : V → W), G.n = d ∧
      Function.Injective i ∧ ∀ x y, i y ∈ G.S (i x) ↔ y ∈ S x :=
  complete_aux d (d+1) S hr hs h1 (fun _ => Nat.le_add_left _ _)

end
end Diamond

/-! The degree-19 matching holds in every component, regardless of the root. -/
namespace Diamond

set_option maxHeartbeats 3000000 in
/-- The two cost inequalities in Section 6, expanded without subtraction.
Both are necessary for an edge of any component at degree 19. -/
theorem degree19 :
    ∀ t : Fin 10, ∀ i j : Fin 19,
    i.val + t.val + 2 ≤ 20 → j.val ≤ 2*t.val →
    i.val*(22+2*t.val) + 19*j.val + 2*(t.val*t.val) + 2 ≤
      i.val*i.val + j.val*(t.val+3*i.val) + 19*t.val →
    i.val*(2+2*t.val) + 20*j.val + 2*(t.val*t.val) + 2 ≤
      j.val*(t.val+2*i.val) + 19*t.val →
    i.val = 0 ∨ i.val+j.val ≤ 1 ∨ ((t.val = 4 ∨ t.val = 5) ∧ i.val = 1 ∧ j.val = 1) := by
  decide +kernel

lemma outside19 (t i j : ℕ) (ht : 2*(t:ℝ) < 19)
    (hi : (i:ℝ) + t + 2 ≤ 20) (hj : (j:ℝ) ≤ 2*t)
    (h₁ : (i:ℝ)*(22+2*t-i) + j*(19-(t:ℝ)-3*i) ≤ (t:ℝ)*(19-2*t)-2)
    (h₂ : 2*(i:ℝ) + j + i*(2*(t:ℝ)-j) + (19-(t:ℝ)-i)*j ≤ (t:ℝ)*(19-2*t)-2) :
    (i:ℝ)^2/2+i*(j:ℝ) < 2 := by
  have ht' : 2*t < 19 := by exact_mod_cast ht
  have hi' : i+t+2 ≤ 20 := by exact_mod_cast hi
  have hj' : j ≤ 2*t := by exact_mod_cast hj
  have h₁' : i*(22+2*t)+19*j+2*(t*t)+2 ≤ i*i+j*(t+3*i)+19*t := by
    exact_mod_cast (show (i:ℝ)*(22+2*t)+19*j+2*((t:ℝ)*t)+2 ≤
      (i:ℝ)*i+j*((t:ℝ)+3*i)+19*t by linarith only [h₁])
  have h₂' : i*(2+2*t)+20*j+2*(t*t)+2 ≤ j*(t+2*i)+19*t := by
    exact_mod_cast (show (i:ℝ)*(2+2*t)+20*j+2*((t:ℝ)*t)+2 ≤
      (j:ℝ)*(t+2*(i:ℝ))+19*t by linarith only [h₂])
  have h : i = 0 ∨ i+j ≤ 1 ∨ ((t = 4 ∨ t = 5) ∧ i = 1 ∧ j = 1) :=
    degree19 ⟨t,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ hi' hj' h₁' h₂'
  rcases (show i = 0 ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) by omega) with
    rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

namespace Host
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : Host V} {F : Edges V}

/-- All cross-component conflicts form a matching. In particular the edges
outside any one block can forbid at most one color per edge of that block. -/
theorem Core.matching19 (h : G.Core F) (hd : G.n = 19) (u : V) {a : Sym2 V}
    (ha : a ∈ block F u) : (G.closed (F \ block F u) a).card ≤ 1 := by
  induction a using Sym2.ind with
  | _ v w =>
    obtain ⟨e,hv⟩ := mem_block.mp ha
    have hd' : G.d = 19 := by simp [d,hd]
    have hM : G.M = 20 := by rw [M,hd']; norm_num
    have hs : 2 ≤ sz (G.W v w ∩ comp F u) := by
      have hsub : ({v,w} : Finset V) ⊆ G.W v w ∩ comp F u :=
        insert_subset (mem_inter.mpr ⟨h.ok.first e,hv⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h.ok.second e,adj_mem e hv⟩))
      simpa [sz,(h.ok e).1] using sz_le hsub
    have hb := h.budget e
    rw [loss,hd'] at hb
    have hsum := sum_le_sum_of_subset_of_nonneg (f := G.slots F v w)
      (show G.W v w ∩ comp F u ⊆ G.W v w from inter_subset_left)
      (fun x _ _ => h.ok.slot_nn v w x)
    have hm := h.ok.exterior_miss e hv
    dsimp only at hm
    rw [hM] at hm
    have h1 := h.exterior_loss e hv
    dsimp only at h1
    rw [hd'] at h1
    have hlt : G.h (F \ block F u) v w < 2 := by
      apply (h.ok.outer_count u v w).trans_lt
      apply outside19 (G.S v \ G.S w).card (G.W v w ∩ (comp F u)ᶜ).card
        (G.P v w ∩ (comp F u)ᶜ).card
      · exact (h.t_lt e).trans_eq hd'
      · linarith! only [hs,sz_partition (G.W v w) (comp F u),G.sz_W v w,hM]
      · exact (sz_inter_left _ _).trans_eq (G.sz_P v w)
      · linarith! only [h1]
      · linarith! only [hsum,hb,hm,h.ok.slots_inside e hv]
    unfold Host.h sz at hlt
    have hl : (G.closed (F \ block F u) s(v,w)).card < 2 := by exact_mod_cast hlt
    omega

end Host
#print axioms degree19
#print axioms Host.Core.matching19
#print axioms Path.three_steps
#print axioms Cut.no_cross
#print axioms Vol.certificate
#print axioms Host.Root.matching_room
#print axioms Host.Root.lists
#print axioms Host.Root.one_omission
#print axioms Host.Root.extend
#print axioms Host.regular

end Diamond

namespace Arxiv.«2606.06831»

open SimpleGraph

variable {V : Type*}

/-- An edge coloring `c` of `G` is a D-coloring if it is proper and every diamond subgraph is
rainbow. The coloring is a function on the edges of `G`, that is on the subtype `G.edgeSet`, so
that a graph with no edges has the empty coloring and uses no colors.

A diamond has a vertex pair $a, b$ joined to two vertices $x, y$, with $a \sim b$, and `x`, `y` both
adjacent to `a` and `b`. Its only pairs of disjoint edges are $ax, by$ and $ay, bx$; all other pairs
of edges meet and are separated by properness. -/
def IsDColoring (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  (∀ u v w (huv : G.Adj u v) (huw : G.Adj u w), v ≠ w →
    c ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ≠ c ⟨s(u, w), G.mem_edgeSet.mpr huw⟩) ∧
  ∀ a b x y (hax : G.Adj a x) (hay : G.Adj a y) (hbx : G.Adj b x) (hby : G.Adj b y),
    G.Adj a b → x ≠ y →
    c ⟨s(a, x), G.mem_edgeSet.mpr hax⟩ ≠ c ⟨s(b, y), G.mem_edgeSet.mpr hby⟩ ∧
    c ⟨s(a, y), G.mem_edgeSet.mpr hay⟩ ≠ c ⟨s(b, x), G.mem_edgeSet.mpr hbx⟩

/-- The D-chromatic index of `G`: the least number of colors in a D-coloring. -/
noncomputable def dChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : G.edgeSet → Fin k, IsDColoring G c}

/--
**Conjecture 1.4** of the paper: every finite graph of maximum degree $\Delta$ has D-chromatic index
at most $\Delta^2 / 2 + \Delta / 2 = \binom{\Delta + 1}{2}$.
-/
@[category research solved, AMS 5]
theorem d_chromatic_index_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    dChromaticIndex G ≤ (G.maxDegree + 1).choose 2 := by
  classical
  let S (x : V) := insert x (G.neighborFinset x)
  have hr (x : V) : x ∈ S x := Finset.mem_insert_self _ _
  have hs : Diamond.Sym S := by
    intro x y
    simp only [S, Finset.mem_insert, mem_neighborFinset]
    exact or_congr eq_comm (G.adj_comm x y)
  have hc (x : V) : (S x).card ≤ G.maxDegree + 1 := by
    rw [show S x = insert x (G.neighborFinset x) from rfl,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x), card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (G.degree_le_maxDegree x) _
  obtain ⟨W,fw,H,i,hd,hi,he⟩ := Diamond.complete G.maxDegree S hr hs hc
  have _ : Fintype W := fw
  obtain ⟨c,hbound,hsep⟩ := H.regular
  have link {x y : V} (h : G.Adj x y) : i y ∈ H.S (i x) :=
    (he x y).mpr (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr h))
  have edge {x y : V} (h : G.Adj x y) : s(i x,i y) ∈ H.edges :=
    Diamond.Host.mem_edges.mpr ⟨fun hh => h.ne (hi hh),link h⟩
  have le (e : G.edgeSet) : c (Sym2.map i e.val) < (G.maxDegree + 1).choose 2 := by
    rw [← hd]
    apply hbound
    obtain ⟨e,he'⟩ := e
    induction e using Sym2.ind with
    | _ x y => exact edge (G.mem_edgeSet.mp he')
  let f (e : G.edgeSet) : Fin ((G.maxDegree + 1).choose 2) := ⟨_,le e⟩
  have sep (a b x y : V) (hab : G.Adj a b) (hxy : G.Adj x y)
      (hne : s(a,b) ≠ s(x,y)) (hsee : H.sees s(i a,i b) s(i x,i y)) :
      f ⟨s(a,b),G.mem_edgeSet.mpr hab⟩ ≠ f ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩ := by
    intro h
    have hne' : s(i a,i b) ≠ s(i x,i y) := by
      simpa only [ne_eq,Sym2.eq_iff,hi.eq_iff] using hne
    exact hsep _ (edge hab) _ (edge hxy) hne' hsee (congrArg Fin.val h)
  apply Nat.sInf_le
  refine ⟨f,?_,?_⟩
  · intro u v w huv huw hn
    apply sep u v u w huv huw (by grind [Sym2.eq_iff])
    exact ⟨i u,i v,i u,i w,rfl,rfl,H.self _,link huv.symm,link huw⟩
  · intro a b x y hax hay hbx hby hab _
    have hn := hab.ne
    have hx := hbx.ne
    have hy := hby.ne
    constructor
    · apply sep a x b y hax hby (by grind [Sym2.eq_iff])
      exact ⟨i a,i x,i b,i y,rfl,rfl,link hab,link hbx.symm,link hay⟩
    · apply sep a y b x hay hbx (by grind [Sym2.eq_iff])
      exact ⟨i a,i y,i b,i x,rfl,rfl,link hab,link hby.symm,link hax⟩

#print axioms d_chromatic_index_le

end Arxiv.«2606.06831»
