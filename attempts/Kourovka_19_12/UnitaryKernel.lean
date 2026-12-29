import FormalConjecturesUtil

/-! Local coefficient calculation in unitary_cyclic.md (17).
The arguments a,b are arbitrary multiplicities of a unitary prime.
Q is its field parameter, T the signed inverse power. -/
namespace Kourovka.«19.12».UnitaryKernel
open Finset

def u (T : ℚ) (a : ℕ) : ℚ := if a = 0 then 1 else 1 - T

def tail (Q T : ℚ) (a b : ℕ) : ℚ :=
  ∑ i ∈ range (min a b + 1), (Q*T)^i * u T (a-i) * u T (b-i)

def localFactor (Q ε T : ℚ) (a b : ℕ) : ℚ :=
  ∑ i ∈ range (min a b + 1),
    (if i = 0 then 1 else (Q-ε)*Q^(i-1)) * T^i * u T (a-i) * u T (b-i)

theorem tail_step (Q T : ℚ) (a b : ℕ) :
    tail Q T (a+1) (b+1) = (1-T)^2 + Q*T * tail Q T a b := by
  unfold tail
  rw [show min (a+1) (b+1) = min a b + 1 by omega, sum_range_succ', mul_sum]
  simp only [pow_zero, Nat.sub_zero, one_mul, Nat.add_sub_add_right]
  rw [add_comm, show u T (a+1) * u T (b+1) = (1-T)^2 by simp [u, sq]]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem factor_step (Q ε T : ℚ) (a b : ℕ) :
    localFactor Q ε T (a+1) (b+1) = (1-T)^2 + (Q-ε)*T * tail Q T a b := by
  unfold localFactor tail
  rw [show min (a+1) (b+1) = min a b + 1 by omega, sum_range_succ', mul_sum]
  simp only [pow_zero, Nat.sub_zero, one_mul, Nat.add_sub_add_right, Nat.add_sub_cancel,
    Nat.succ_ne_zero, ite_false, ite_true]
  rw [add_comm, show u T (a+1) * u T (b+1) = (1-T)^2 by simp [u, sq]]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ, mul_pow]
  ring

theorem tail_negative (Q t : ℚ) (ht : 0 ≤ t) (hq : 0 ≤ Q) (hqt : Q*t ≤ 1)
    (a b : ℕ) : 0 ≤ tail Q (-t) a b ∧ tail Q (-t) a b ≤ (1+t)^2 := by
  induction a generalizing b with
  | zero =>
    cases b <;> constructor <;> simp [tail, u, sq] <;> nlinarith
  | succ a ih =>
    cases b with
    | zero => constructor <;> simp [tail, u, sq] <;> nlinarith
    | succ b =>
      rw [tail_step, sub_neg_eq_add, mul_neg, neg_mul, ← sub_eq_add_neg]
      obtain ⟨hlo,hhi⟩ := ih b
      have h₁ := mul_le_mul_of_nonneg_right hqt hlo
      rw [one_mul] at h₁
      exact ⟨sub_nonneg.mpr (h₁.trans hhi), sub_le_self _ (mul_nonneg (mul_nonneg hq ht) hlo)⟩

theorem negative_lower (Q t : ℚ) (ht : 0 ≤ t) (hq : 2 ≤ Q)
    (hsmall : (Q+1)*t ≤ 3/8) (a b : ℕ) :
    1 - (Q+1)*t ≤ localFactor Q (-1) (-t) a b := by
  cases a with
  | zero => cases b <;> simp [localFactor, u] <;> nlinarith
  | succ a =>
    cases b with
    | zero => simp [localFactor, u]; nlinarith
    | succ b =>
      rw [factor_step, sub_neg_eq_add, sub_neg_eq_add, mul_neg, neg_mul, ← sub_eq_add_neg]
      have h := (tail_negative Q t ht (by linarith) (by nlinarith) a b).2
      have hz : 0 ≤ (Q+1)*t := by nlinarith
      calc
        1 - (Q+1)*t ≤ (1-(Q+1)*t)*(1+t)^2 :=
          le_mul_of_one_le_right (by linarith) (by nlinarith)
        _ = (1+t)^2 - (Q+1)*t*(1+t)^2 := by ring
        _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left h hz) _

theorem positive_lower (Q ε t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : 2 ≤ Q) (he : ε ≤ 1) (a b : ℕ) :
    (1-t)^2 ≤ localFactor Q ε t a b := by
  cases a with
  | zero => cases b <;> simp [localFactor, u, sq] <;> nlinarith
  | succ a =>
    cases b with
    | zero => simp [localFactor, u, sq]; nlinarith
    | succ b =>
      rw [factor_step]
      apply le_add_of_nonneg_right
      have hn : ∀ i, 0 ≤ u t i := by intro i; unfold u; split <;> linarith
      have hT : 0 ≤ tail Q t a b := by
        apply sum_nonneg
        intro i _
        exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by linarith) ht) i)
          (hn _)) (hn _)
      exact mul_nonneg (mul_nonneg (by linarith) ht) hT

theorem negative_small (Q : ℚ) (hq : 2 ≤ Q) (r : ℕ) (hr : 3 ≤ r) :
    (Q+1)*(Q^r)⁻¹ ≤ 3/8 := by
  have hQ : 0 < Q := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hQ _)]
  have h : Q^3 ≤ Q^r := pow_le_pow_right₀ (by linarith) hr
  have hu : 4*Q ≤ Q^2*Q := mul_le_mul_of_nonneg_right
    (show (4:ℚ) ≤ Q^2 by nlinarith) hQ.le
  linarith

theorem signed_positive (Q : ℚ) (hq : 2 ≤ Q) (r : ℕ) (hr : 2 ≤ r)
    (a b : ℕ) (ε : ℚ) (he : ε = 1 ∨ ε = -1) :
    0 < localFactor Q ε ((ε*Q)^r)⁻¹ a b := by
  have hQ : 0 < Q := by linarith
  have hl : 1 < Q^r := one_lt_pow₀ (by linarith) (by omega)
  have hpos : 0 < (Q^r)⁻¹ := by positivity
  have hs : (Q^r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have hp : ∀ v : ℚ, v ≤ 1 → 0 < localFactor Q v (Q^r)⁻¹ a b := by
    intro v hv
    exact lt_of_lt_of_le (pow_pos (sub_pos.mpr hs) 2)
      (positive_lower Q v _ hpos.le hs.le hq hv a b)
  rcases he with rfl | rfl
  · rw [one_mul]
    exact hp _ le_rfl
  · rw [neg_one_mul]
    rcases Nat.even_or_odd r with h | h
    · rw [h.neg_pow]
      exact hp _ (by norm_num)
    · rw [h.neg_pow, inv_neg]
      have hr' : 3 ≤ r := by obtain ⟨k,hk⟩ := h; omega
      have hb := negative_small Q hq r hr'
      exact lt_of_lt_of_le (by linarith) (negative_lower Q _ hpos.le hq hb a b)

#print axioms tail_step
#print axioms factor_step
#print axioms tail_negative
#print axioms negative_lower
#print axioms positive_lower
#print axioms negative_small
#print axioms signed_positive
end Kourovka.«19.12».UnitaryKernel

