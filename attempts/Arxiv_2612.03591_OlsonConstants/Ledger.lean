/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Tariff

/-!
# A recurrence for proving a uniform quadratic bound for all support sizes
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fifth

open Finset Support Moment Growth

/-- The first argument after m and I is one less than the current size. -/
def passes (m I : ℕ) : ℕ → ℕ → Bool
  | 0, u => decide (m*m ≤ 5*(u+2))
  | r+1, u => decide (m*m ≤ 5*u+2*(r+1)*(r+1)) &&
      passes m I r (u+debit I (r+2) u)

variable {m c j I u : ℕ}

theorem passes_step (hc : 2 ≤ c) (test : passes m I (c-1) u = true) :
    m*m ≤ 5*u+2*(c-1)*(c-1) ∧ passes m I (c-1-1) (u+debit I c u) = true := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, c = r+2 := ⟨c-2,by omega⟩
  change passes m I (r+1) u = true at test
  rw [passes,Bool.and_eq_true,decide_eq_true_eq] at test
  exact test

theorem inv_mono (i j m : ℕ) (le : i ≤ j) (hi : j ≤ m) :
    2^i*(m-i+1) ≤ 2^j*(m-j+1) := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply (ih (by omega)).trans
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem inv_small {m i : ℕ} (hm : m < 160) (hi : i ≤ m)
    (loss : 5*(2^i*(m-i+1)) < m*m) : i ≤ 5 := by
  by_contra! big
  have hh := inv_mono 6 i m big hi
  have low : 5*(2^6*(m-6+1)) < m*m := (Nat.mul_le_mul_left 5 hh).trans_lt loss
  have he : m-6+1+5 = m := by omega
  have ht := Nat.mul_le_mul_right m (show m ≤ 159 by omega)
  have hz := Nat.mul_le_mul_left m (show 6 ≤ m by omega)
  by_cases h : m ≤ 10
  · nlinarith [Nat.mul_le_mul h h]
  · nlinarith

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3200 in
theorem check_prefix : ∀ m : Fin 156, passes (m.val+4) 5 (m.val+3) 0 = true := by
  decide +kernel

#print axioms passes_step
#print axioms inv_mono
#print axioms inv_small
#print axioms check_prefix

end Arxiv.«2612.03591».Fifth
