/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Columns1
public import Columns2
public import Columns4
public import Columns7
public import Columns12
public import Columns22
public import Columns39
public import Columns80
public import Columns147

/-!
# All interval checks for products through 233
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

theorem checked_strips {h L : ℕ} (ph : 0 < h) (pl : 0 < L)
    (bound : L*h ≤ 233) : ReadyStrip h L := by
  by_cases hi1 : h < 2
  · have step := grid1 ⟨h-1,by omega⟩
    change groupPlan (h-1+1) (plan1.getD (h-1) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at step
    exact group_plan ph pl bound step
  by_cases hi2 : h < 4
  · have step := grid2 ⟨h-2,by omega⟩
    change groupPlan (h-2+2) (plan2.getD (h-2) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 2 ≤ h)] at step
    exact group_plan ph pl bound step
  by_cases hi4 : h < 7
  · have step := grid4 ⟨h-4,by omega⟩
    change groupPlan (h-4+4) (plan4.getD (h-4) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 4 ≤ h)] at step
    exact group_plan ph pl bound step
  by_cases hi7 : h < 12
  · have step := grid7 ⟨h-7,by omega⟩
    change groupPlan (h-7+7) (plan7.getD (h-7) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 7 ≤ h)] at step
    exact group_plan ph pl bound step
  by_cases hi12 : h < 22
  · have step := grid12 ⟨h-12,by omega⟩
    change groupPlan (h-12+12) (plan12.getD (h-12) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 12 ≤ h)] at step
    exact group_plan ph pl bound step
  by_cases hi22 : h < 39
  · have step := grid22 ⟨h-22,by omega⟩
    change groupPlan (h-22+22) (plan22.getD (h-22) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 22 ≤ h)] at step
    exact group_plan ph pl bound step
  by_cases hi39 : h < 80
  · have step := grid39 ⟨h-39,by omega⟩
    change groupPlan (h-39+39) (plan39.getD (h-39) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 39 ≤ h)] at step
    exact group_plan ph pl bound step
  by_cases hi80 : h < 147
  · have step := grid80 ⟨h-80,by omega⟩
    change groupPlan (h-80+80) (plan80.getD (h-80) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 80 ≤ h)] at step
    exact group_plan ph pl bound step
  by_cases hi147 : h < 234
  · have step := grid147 ⟨h-147,by omega⟩
    change groupPlan (h-147+147) (plan147.getD (h-147) []) = true at step
    rw [Nat.sub_add_cancel (by omega : 147 ≤ h)] at step
    exact group_plan ph pl bound step
  have := Nat.mul_le_mul_right h pl
  omega

#print axioms checked_strips

end Arxiv.«2612.03591».Threshold
