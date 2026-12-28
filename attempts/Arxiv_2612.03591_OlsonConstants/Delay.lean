/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Relief

/-!
# Paying for the initial deletions

Take s with m ≤ s². After at most 3s deletions in the same group, the
complement is large enough to apply the near-linear bound. At a change
of group, combine doubling with either induction or the rough bound.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support

def Delay (s j c w : ℕ) : Prop :=
  Warm j c w ∧ (j-2*s)*c ≤ 4*w ∨ s*c ≤ 4*w

variable {s j c w d m : ℕ}

theorem delay_pass (big : s*c ≤ 4*w) : Delay s (j+1) (c-1) (w+d) :=
  Or.inr ((Nat.mul_le_mul_left s (Nat.sub_le c 1)).trans (big.trans (by omega)))

theorem delay_step (hi : c ≤ s*s) (start : Delay s j c w)
    (gain : min c (2*w+4) ≤ 4*d) : Delay s (j+1) (c-1) (w+d) := by
  rcases start with ⟨hw,hu⟩ | big
  · refine .inl ⟨warm_step hw gain,?_⟩
    by_cases hj : 2*s ≤ j
    · have hc : c ≤ 2*w+4 := by
        rcases hw with full|low
        · exact full
        nlinarith [Nat.mul_le_mul hj hj]
      rw [min_eq_left hc] at gain
      rw [show j+1-2*s=(j-2*s)+1 by omega]
      refine (Nat.mul_le_mul_left _ (Nat.sub_le c 1)).trans ?_
      rw [add_mul,one_mul]
      omega
    · rw [show j+1-2*s=0 by omega,zero_mul]
      omega
  exact delay_pass big

theorem delay_done (h : Delay s j c w) (late : 3*s ≤ j) : s*c ≤ 4*w := by
  rcases h with ⟨_,hu⟩ | big
  · exact (Nat.mul_le_mul_right c (by omega : s ≤ j-2*s)).trans hu
  exact big

theorem initial_cost (eq : j+c=m) (early : j < 3*s) :
    (m-14*s)^2 ≤ 2*(w+d)+(c-1-11*s)^2 := by
  have := Nat.pow_le_pow_left (by omega : m-14*s ≤ c-1-11*s) 2
  omega

theorem loss_cost (hc : 11*s < c) (gain : c ≤ d+10*s)
    (pot : (m-14*s)^2 ≤ 2*w+(c-11*s)^2) :
    (m-14*s)^2 ≤ 2*(w+d)+(c-1-11*s)^2 := by
  rw [show c-11*s = c-1-11*s+1 by omega] at pot
  nlinarith [show c-1-11*s+1 ≤ d by omega]

theorem subgroup_cost {k t : ℕ} (hc : 11*s ≤ k) (hi : k < s*s)
    (rough : k*k+2 ≤ 16*t) (prior : (k-14*s)^2 ≤ 2*t) :
    (k+1-11*s)^2 ≤ 4*t := by
  by_cases low : k+2 ≤ 22*s
  · have h : 2*(k+1-11*s) ≤ k := by omega
    nlinarith [Nat.mul_le_mul h h]
  have hs : 7 ≤ s := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right s h.le]
  have h : 5*(k+1-11*s) ≤ 7*(k-14*s) := by omega
  nlinarith [Nat.mul_le_mul h h]

#print axioms delay_pass
#print axioms delay_step
#print axioms delay_done
#print axioms initial_cost
#print axioms loss_cost
#print axioms subgroup_cost

end Arxiv.«2612.03591».Growth
