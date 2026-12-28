/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Ledger
public import Ramp

/-!
# An unconditional schedule for a fifth of the square
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fifth

open Finset Support Moment Growth

variable {m i j u : ℕ}

theorem inv_large (hm : 160 ≤ m) (hi : i ≤ m)
    (loss : 5*(2^i*(m-i+1)) < m*m) : i ≤ m/20 := by
  by_contra! big
  have low := inv_mono (m/20+1) i m big hi
  have grow := exponential_eight (show 8 ≤ m/20 by omega)
  have h₁ : m ≤ 2^(m/20+1) := by omega
  have h₂ : m ≤ 5*(m-(m/20+1)+1) := by omega
  have h := Nat.mul_le_mul h₁ h₂
  linarith only [low,h,loss]

theorem pass_large (hm : 160 ≤ m) (r : ℕ) (eq : j+(r+1) = m)
    (hr : Ramp m j (r+1) u) (pot : Reserve m (r+1) u) :
    passes m (m/20) r u = true := by
  induction r generalizing j u with
  | zero =>
    unfold Reserve at pot
    rw [show 0+1-m/40 = 0 by omega,mul_assoc 4] at pot
    rw [passes,decide_eq_true_eq]
    omega
  | succ r ih =>
    rw [passes,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · unfold Reserve at pot
      have h : r+1+1-m/40 ≤ r+1 := by omega
      nlinarith [Nat.mul_le_mul h h]
    · have step := debit_rate (m/20) (r+2) u
      rw [Nat.div_div_eq_div_mul] at step
      exact ih (j := j+1) (by omega) (ramp_step hm eq hr step)
        (reserve_step eq hr step pot (by omega))

theorem fifth_schedule (hm : 4 ≤ m) (hi : i ≤ m)
    (loss : 5*(2^i*(m-i+1)) < m*m) :
    ∃ I, i ≤ I ∧ passes m I (m-1) 0 = true := by
  by_cases small : m < 160
  · refine ⟨5,inv_small small hi loss,?_⟩
    have h := check_prefix ⟨m-4,by omega⟩
    change passes (m-4+4) 5 (m-4+3) 0 = true at h
    rwa [show m-4+4 = m by omega,show m-4+3 = m-1 by omega] at h
  · refine ⟨m/20,inv_large (by omega) hi loss,?_⟩
    apply pass_large (j := 0) (by omega) _ (by omega)
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      exact ramp_start (by omega)
    · exact reserve_ready (j := 0) (by omega) (by omega)

#print axioms inv_large
#print axioms pass_large
#print axioms fifth_schedule

end Arxiv.«2612.03591».Fifth
