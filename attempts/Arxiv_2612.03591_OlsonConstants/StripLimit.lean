/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PrefixCap
public import StripPlan

/-!
# The minimum size used for each possible rectangle area
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def stripLimit (M : ℕ) : ℕ :=
  ([0,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,
   26,26,26,26,26,26,26,27,27,29,29,30,30,31,31,32,32,33,33,34,34,35,35,36,36,
   37,37,39,39,40,40,41,41,42,42,43,43,44,45,45,45,47,47,48,48,49,49,50,50,51,
   51,52,53,53,53,55,56,56,56,57,57,58,59,59,59,61,61,61,62,62,62,64,64,65,66,
   66,66,67,67,68,69,69,69,70,70,71,71,72,72,73,74,75,77,77,77,77,77,78,78,79,
   79,81,81,82,82,84,84,84,86,86,86,86,86,87,87,90,90,90,90,91,91,92,94,94,94,
   95,95,100,100,100,100,100,100,100,100,105,105,105,105,105,105,105,105,110,110,110,110,110,110,110,
   110,111,111,112,112,113,114,114,115,116,116,117,117,118,119,119,120,121,121,122,122,123,124,124,125,
   126,126,127,127,128,129,129,130,131,131,132,132,133,134,134,135,136,136,137,137,138,139,139,140,141,
   141,142,142,143,144,144,145,146,146] : List ℕ).getD M 147

def usable (R c : ℕ) : Bool :=
  let z := (R*c-1)/20000
  decide (26 ≤ c ∧ c < 147 ∧ 0 < R ∧ R ≤ 40000 ∧ z ≤ 233 ∧ stripLimit z ≤ c)

def linePlan (h L : ℕ) (entry : ℕ × StripPlan) : Bool :=
  decide (entry.1 ≤ stripLimit (L*h)) &&
    stripPlan 96 h L (prefixCap 63 h) entry.1 (16*entry.1) entry.2

def groupPlan (h : ℕ) (column : List (ℕ × StripPlan)) : Bool :=
  (List.range (233/h)).all fun i => linePlan h (i+1) (column.getD i (0,0,[],[]))

def ReadyStrip (h L : ℕ) : Prop := ∃ entry, linePlan h L entry = true

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem limit_grows : ∀ i : Fin 233, stripLimit i ≤ stripLimit (i.val+1) := by decide +kernel

theorem limit_le {x y : ℕ} (le : x ≤ y) (hi : y ≤ 233) :
    stripLimit x ≤ stripLimit y := by
  induction y,le using Nat.le_induction with
  | base => exact le_rfl
  | succ y le ih => exact (ih (by omega)).trans (limit_grows ⟨y,by omega⟩)

theorem use_limit {R c M : ℕ} (test : usable R c = true) (small : 20000*M < R*c) :
    26 ≤ c ∧ c < 147 ∧ M < 2*c ∧ M ≤ 233 ∧ stripLimit M ≤ c := by
  simp only [usable,decide_eq_true_eq] at test
  obtain ⟨lo,hi,_,bound,n,fee⟩ := test
  have r := Nat.mul_le_mul_right c bound
  have le : M ≤ (R*c-1)/20000 := by omega
  exact ⟨lo,hi,by omega,le.trans n,(limit_le le n).trans fee⟩

theorem group_plan {h L : ℕ} {rows : List (ℕ × StripPlan)} (ph : 0 < h) (pl : 0 < L)
    (bound : L*h ≤ 233) (check : groupPlan h rows = true) : ReadyStrip h L := by
  have le : L ≤ 233/h := (Nat.le_div_iff_mul_le ph).mpr bound
  have pass := List.all_eq_true.mp check (L-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel pl] at pass
  exact ⟨_,pass⟩

#print axioms limit_grows
#print axioms limit_le
#print axioms use_limit
#print axioms group_plan

end Arxiv.«2612.03591».Threshold
