/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Coarse

/-!
# An explicit support curve from size 80 to size 219
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Arxiv.«2612.03591».Bracket

/-- A computable support bound for switching between loss estimates. -/
def baseline (k : ℕ) : ℕ :=
  if k < 80 then fifthFloor k
  else if k < 220 then ((1000+3*k)*k*k+4999)/5000
  else (3*k*k+9)/10

def initialTest (k : ℕ) : Bool :=
  let w := baseline k
  decide (w ≤ 20000) && Bracket.check (126250000 - 1000*w) k 500

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem portion80 : ∀ i : Fin 20, initialTest (i.val+80) = true := by
  decide +kernel

theorem portion100 : ∀ i : Fin 20, initialTest (i.val+100) = true := by
  decide +kernel

theorem portion120 : ∀ i : Fin 20, initialTest (i.val+120) = true := by
  decide +kernel

theorem portion140 : ∀ i : Fin 20, initialTest (i.val+140) = true := by
  decide +kernel

theorem portion160 : ∀ i : Fin 20, initialTest (i.val+160) = true := by
  decide +kernel

theorem portion180 : ∀ i : Fin 20, initialTest (i.val+180) = true := by
  decide +kernel

theorem portion200 : ∀ i : Fin 20, initialTest (i.val+200) = true := by
  decide +kernel

theorem portion_test {k : ℕ} (hk : 80 ≤ k) (ht : k < 220) : initialTest k = true := by
  by_cases hi80 : k < 100
  · have test := portion80 ⟨k-80,by omega⟩
    change initialTest (k-80+80) = true at test
    rwa [Nat.sub_add_cancel (by omega : 80 ≤ k)] at test
  by_cases hi100 : k < 120
  · have test := portion100 ⟨k-100,by omega⟩
    change initialTest (k-100+100) = true at test
    rwa [Nat.sub_add_cancel (by omega : 100 ≤ k)] at test
  by_cases hi120 : k < 140
  · have test := portion120 ⟨k-120,by omega⟩
    change initialTest (k-120+120) = true at test
    rwa [Nat.sub_add_cancel (by omega : 120 ≤ k)] at test
  by_cases hi140 : k < 160
  · have test := portion140 ⟨k-140,by omega⟩
    change initialTest (k-140+140) = true at test
    rwa [Nat.sub_add_cancel (by omega : 140 ≤ k)] at test
  by_cases hi160 : k < 180
  · have test := portion160 ⟨k-160,by omega⟩
    change initialTest (k-160+160) = true at test
    rwa [Nat.sub_add_cancel (by omega : 160 ≤ k)] at test
  by_cases hi180 : k < 200
  · have test := portion180 ⟨k-180,by omega⟩
    change initialTest (k-180+180) = true at test
    rwa [Nat.sub_add_cancel (by omega : 180 ≤ k)] at test
  by_cases hi200 : k < 220
  · have test := portion200 ⟨k-200,by omega⟩
    change initialTest (k-200+200) = true at test
    rwa [Nat.sub_add_cancel (by omega : 200 ≤ k)] at test
  omega

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}

theorem baseline_bound (ha : IsZeroSumFree A) : baseline A.card ≤ (sums A id).card := by
  by_cases small : A.card < 80
  · rw [baseline,ite_eq_left small]
    exact floor_le ha
  by_cases mid : A.card < 220
  · have t := portion_test (by omega) mid
    simp only [initialTest,Bool.and_eq_true,decide_eq_true_eq] at t
    let d := 126250000 - 1000*baseline A.card
    have b : 305*(A.card-1)*(A.card-1) ≤ d := by
      have h : A.card-1 ≤ 219 := by omega
      have h' := Nat.mul_le_mul (Nat.mul_le_mul_left 305 h) h
      unfold d
      omega
    have h := at_left (low_start b) t.2 ha rfl
    unfold requirement at h
    omega
  have h := three_tenths ha (by omega)
  rw [baseline,ite_eq_right small,ite_eq_right mid]
  omega

#print axioms portion80
#print axioms portion100
#print axioms portion120
#print axioms portion140
#print axioms portion160
#print axioms portion180
#print axioms portion200
#print axioms portion_test
#print axioms baseline_bound

end Arxiv.«2612.03591».Threshold
