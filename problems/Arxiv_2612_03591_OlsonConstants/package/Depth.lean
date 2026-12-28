/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BandPlan

/-!
# A common depth and at most ten omitted slots
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {m h R a u J : ℕ}

theorem depth_bounds (p : 0 < h) (slim : 5*h < m) (hu : u = depthAt m h) :
    2*(u*h)+h < m ∧ m ≤ 2*(u*h)+3*h ∧ 2 ≤ u ∧ m < 3*((u+1)*h) := by
  rw [depthAt] at hu
  have h₁ : u*(2*h) ≤ m-h-1 := (Nat.le_div_iff_mul_le (by omega)).mp hu.le
  have h₂ : m-h-1 < (u+1)*(2*h) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have h₃ : 2 ≤ u := by rw [hu,Nat.le_div_iff_mul_le (by omega)]; omega
  refine ⟨?_,?_,h₃,?_⟩ <;> nlinarith [Nat.sub_add_cancel (show 1 ≤ m-h by omega),
    Nat.sub_add_cancel (show h ≤ m by omega),Nat.mul_le_mul_right h h₃]

theorem deep_room (cap : 2*a ≤ h)
    (num : m ≤ h*R+a) (early : 2*(u*h)+h < m) :
    u < R ∧ m < 2*(R-u)*h := by
  have lt : u < R := by
    by_contra! low
    nlinarith [Nat.mul_le_mul_right h low]
  have eq := Nat.sub_add_cancel lt.le
  exact ⟨lt,by nlinarith [congrArg (fun x => x*h) eq]⟩

theorem deep_deficit (room : u < R) (bound : m < 2*(R-u)*h)
    (cost : 2*h*J ≤ 11*m) : J/(R-u) ≤ 10 := by
  by_contra! bad
  have le := (Nat.le_div_iff_mul_le (show 0 < R-u by omega)).mp (show 11 ≤ J/(R-u) by omega)
  nlinarith [Nat.mul_le_mul_right h le]

theorem deep_exact (bound : m < 2*(R-u)*h) (loss : 2*h*J < m) :
    J/(R-u) ≤ 0 := by
  rw [Nat.div_eq_of_lt (show J < R-u by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_right h bad])]

theorem initial_omissions (slim : 5*h < m) (cap : 2*a ≤ h)
    (num : m ≤ h*R+a) (cost : 2*h*J ≤ 11*m) : 1 < R ∧ J/(R-1) ≤ 7 := by
  have lt : 1 < R := by
    by_contra! low
    nlinarith [Nat.mul_le_mul_right h low]
  refine ⟨lt,?_⟩
  by_contra! bad
  have le := (Nat.le_div_iff_mul_le (show 0 < R-1 by omega)).mp (show 8 ≤ J/(R-1) by omega)
  have eq := Nat.sub_add_cancel lt.le
  nlinarith [Nat.mul_le_mul_right h le,congrArg (fun x => x*h) eq]

theorem final_depth (slim : 5*h < m) (num : h*R ≤ m+h) (cost : 2*h*J ≤ 11*m) :
    h*(R+J) ≤ 7*m := by nlinarith

#print axioms depth_bounds
#print axioms deep_room
#print axioms deep_deficit
#print axioms deep_exact
#print axioms initial_omissions
#print axioms final_depth

end Arxiv.«2612.03591».Threshold
