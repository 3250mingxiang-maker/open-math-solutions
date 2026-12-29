import FormalConjecturesUtil

/-! The ascending fractional transport of linear_growth.md §5, viewed on
the disjoint union of both lists. High vertices have no outgoing demand. -/
namespace Kourovka.«19.12».Ascending

variable {ι : Type*} [Fintype ι]

def remaining (w : ι → ℚ) (P : ι → ι → ℚ) : ℕ → ι → ℚ
  | 0 => w
  | k+1 => fun i => w i - ∑ j, remaining w P k j * P j i

theorem bounded (w : ι → ℚ) (P : ι → ι → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, 0 ≤ P i j)
    (hc : ∀ i, ∑ j, w j * P j i ≤ w i) (k : ℕ) :
    ∀ i, 0 ≤ remaining w P k i ∧ remaining w P k i ≤ w i := by
  induction k with
  | zero => exact fun i => ⟨hw i, le_rfl⟩
  | succ k ih =>
    intro i
    rw [remaining]
    refine ⟨sub_nonneg.mpr (le_trans ?_ (hc i)), sub_le_self _ ?_⟩
    · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ih j).2 (hp j i)
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j).1 (hp j i)

theorem stable (w : ι → ℚ) (P : ι → ι → ℚ) (d : ι → ℕ)
    (ha : ∀ i j, P i j ≠ 0 → d i < d j) (k : ℕ) :
    ∀ i, d i ≤ k → remaining w P (k+1) i = remaining w P k i := by
  induction k with
  | zero =>
    intro i hi
    rw [remaining, remaining, sub_eq_self]
    apply Finset.sum_eq_zero
    intro j _
    have hj : P j i = 0 := by
      by_contra h
      have := ha j i h
      omega
    rw [hj, mul_zero]
  | succ k ih =>
    intro i hi
    change w i - ∑ j, remaining w P (k+1) j * P j i =
      w i - ∑ j, remaining w P k j * P j i
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : P j i = 0
    · simp [h]
    · have := ha j i h
      rw [ih j (by omega)]

/-- A stochastic choice of larger neighbours that respects the capacities
even at full supply yields an actual flow. At a low vertex, incoming plus
outgoing mass is its weight. At a high one, only incoming mass is used. -/
theorem ascending_flow (w : ι → ℚ) (P : ι → ι → ℚ) (d : ι → ℕ) (B : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, 0 ≤ P i j)
    (hc : ∀ i, ∑ j, w j * P j i ≤ w i)
    (ha : ∀ i j, P i j ≠ 0 → d i < d j)
    (hl : ∀ i, d i < B → ∑ j, P i j = 1)
    (hh : ∀ i j, B ≤ d i → P i j = 0) :
    ∃ F : ι → ι → ℚ, (∀ i j, 0 ≤ F i j ∧ F i j ≤ w i * P i j) ∧
      (∀ i j, F i j ≠ 0 → P i j ≠ 0) ∧
      (∀ i, d i < B → (∑ j, F j i) + (∑ j, F i j) = w i) ∧
      (∀ i, B ≤ d i → (∑ j, F j i) + (∑ j, F i j) ≤ ∑ j, w j * P j i) := by
  have h := bounded w P hw hp hc B
  refine ⟨fun i j => remaining w P B i * P i j, ?_, ?_, ?_, ?_⟩
  · exact fun i j => ⟨mul_nonneg (h i).1 (hp i j),
      mul_le_mul_of_nonneg_right (h i).2 (hp i j)⟩
  · intro i j hn hz
    exact hn (by simp only [hz,mul_zero])
  · intro i hi
    rw [← Finset.mul_sum, hl i hi, mul_one, ← stable w P d ha B i hi.le]
    change (∑ j, remaining w P B j * P j i) +
      (w i - ∑ j, remaining w P B j * P j i) = w i
    exact add_sub_cancel ..
  · intro i hi
    simp only [hh i _ hi, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j).2 (hp j i)

/-- Equal consumption inside a subtree leaves precisely the net difference
between the two initial totals after external losses. -/
theorem residual (a b x y common L R : ℚ)
    (hl : a = x + common + L) (hr : b = y + common + R)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (he : L = 0 ∨ R = 0) :
    L + R = |(a - x) - (b - y)| := by
  rw [hl,hr]
  have h : x + common + L - x - (y + common + R - y) = L-R := by ring
  rw [h]
  rcases he with h | h
  · rw [h,zero_add,zero_sub,abs_neg,abs_of_nonneg hR]
  · rw [h,add_zero,sub_zero,abs_of_nonneg hL]

#print axioms bounded
#print axioms stable
#print axioms ascending_flow
#print axioms residual
end Kourovka.«19.12».Ascending
