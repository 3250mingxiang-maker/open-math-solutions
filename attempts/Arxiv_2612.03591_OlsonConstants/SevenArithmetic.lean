/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ThreeSevenths
public import SevenSquares

/-!
# All distributions of the three nonzero pairs modulo seven
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

variable {a b c d i j k p r s t : ℕ}

theorem seven_triangle (hp : 11 ≤ p) (hi : i ≤ b) (hj : j ≤ c) (hk : k ≤ d)
    (price : Seventh a b c d i j k p) :
    (a+b+c+d)*(a+b+c+d+1) ≤ 14*p+2 := by
  obtain ⟨u,hu⟩ := Nat.even_mul_succ_self a
  by_cases left : c+d ≤ 1
  · obtain ⟨r,hr,mod,loss⟩ := one_of_seven hi
    have test := price r hr j hj k hk (by omega)
    exact one_sum_bound hp (a := a) (b := b) (by split at test <;> omega) (by omega)
  by_cases mid : b+d ≤ 1
  · obtain ⟨s,hs,mod,loss⟩ := one_of_seven hj
    have test := price i hi s hs k hk (by omega)
    exact one_sum_bound hp (a := a) (b := c) (by split at test <;> omega) (by omega)
  by_cases right : b+c ≤ 1
  · obtain ⟨t,ht,mod,loss⟩ := one_of_seven hk
    have test := price i hi j hj t ht (by omega)
    exact one_sum_bound hp (a := a) (b := d) (by split at test <;> omega) (by omega)
  by_cases shape : (b=0 ∧ 2≤c ∧ 2≤d) ∨ (c=0 ∧ 2≤d ∧ 2≤b) ∨
      (d=0 ∧ 2≤b ∧ 2≤c)
  · have le := two_positive shape price
    rcases shape with h|h|h
    · rw [h.1,add_zero]
      exact two_sum_bound hp (by rw [h.1,zero_mul,add_zero] at le; exact le)
    · rw [h.1,add_zero]
      exact two_sum_bound hp (by rw [h.1,zero_mul,add_zero] at le; exact le)
    · rw [h.1,add_zero]
      exact two_sum_bound hp (by rw [h.1,zero_mul,add_zero] at le; exact le)
  exact three_sum_bound (three_positive (by omega) (by omega) (by omega) price)

#print axioms seven_triangle

end Arxiv.«2612.03591».Fibres
