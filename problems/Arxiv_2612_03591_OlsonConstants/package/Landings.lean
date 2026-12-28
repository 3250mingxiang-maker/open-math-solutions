/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Flexible

/-!
# Kernel checks of the deletion test from size 250 to size 499
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

/-- Minimum size retained at the end of a successful run, before adding one. -/
def landing (m : ℕ) : ℕ := max 80 (min 200 (min (2*m/3-82) (3*m/4-107)))

def runTest (m : ℕ) : Bool := rangeTest m (landing m)

set_option maxHeartbeats 9500000
set_option maxRecDepth 12000

theorem run250 : ∀ i : Fin 25, runTest (i.val+250) = true := by
  decide +kernel

theorem run275 : ∀ i : Fin 25, runTest (i.val+275) = true := by
  decide +kernel

theorem run300 : ∀ i : Fin 25, runTest (i.val+300) = true := by
  decide +kernel

theorem run325 : ∀ i : Fin 25, runTest (i.val+325) = true := by
  decide +kernel

theorem run350 : ∀ i : Fin 25, runTest (i.val+350) = true := by
  decide +kernel

theorem run375 : ∀ i : Fin 25, runTest (i.val+375) = true := by
  decide +kernel

theorem run400 : ∀ i : Fin 25, runTest (i.val+400) = true := by
  decide +kernel

theorem run425 : ∀ i : Fin 25, runTest (i.val+425) = true := by
  decide +kernel

theorem run450 : ∀ i : Fin 25, runTest (i.val+450) = true := by
  decide +kernel

theorem run475 : ∀ i : Fin 25, runTest (i.val+475) = true := by
  decide +kernel

theorem run_test {m : ℕ} (hm : 250 ≤ m) (ht : m < 500) : rangeTest m (landing m) = true := by
  change runTest m = true
  by_cases hi250 : m < 275
  · have test := run250 ⟨m-250,by omega⟩
    change runTest (m-250+250) = true at test
    rwa [Nat.sub_add_cancel (by omega : 250 ≤ m)] at test
  by_cases hi275 : m < 300
  · have test := run275 ⟨m-275,by omega⟩
    change runTest (m-275+275) = true at test
    rwa [Nat.sub_add_cancel (by omega : 275 ≤ m)] at test
  by_cases hi300 : m < 325
  · have test := run300 ⟨m-300,by omega⟩
    change runTest (m-300+300) = true at test
    rwa [Nat.sub_add_cancel (by omega : 300 ≤ m)] at test
  by_cases hi325 : m < 350
  · have test := run325 ⟨m-325,by omega⟩
    change runTest (m-325+325) = true at test
    rwa [Nat.sub_add_cancel (by omega : 325 ≤ m)] at test
  by_cases hi350 : m < 375
  · have test := run350 ⟨m-350,by omega⟩
    change runTest (m-350+350) = true at test
    rwa [Nat.sub_add_cancel (by omega : 350 ≤ m)] at test
  by_cases hi375 : m < 400
  · have test := run375 ⟨m-375,by omega⟩
    change runTest (m-375+375) = true at test
    rwa [Nat.sub_add_cancel (by omega : 375 ≤ m)] at test
  by_cases hi400 : m < 425
  · have test := run400 ⟨m-400,by omega⟩
    change runTest (m-400+400) = true at test
    rwa [Nat.sub_add_cancel (by omega : 400 ≤ m)] at test
  by_cases hi425 : m < 450
  · have test := run425 ⟨m-425,by omega⟩
    change runTest (m-425+425) = true at test
    rwa [Nat.sub_add_cancel (by omega : 425 ≤ m)] at test
  by_cases hi450 : m < 475
  · have test := run450 ⟨m-450,by omega⟩
    change runTest (m-450+450) = true at test
    rwa [Nat.sub_add_cancel (by omega : 450 ≤ m)] at test
  by_cases hi475 : m < 500
  · have test := run475 ⟨m-475,by omega⟩
    change runTest (m-475+475) = true at test
    rwa [Nat.sub_add_cancel (by omega : 475 ≤ m)] at test
  omega

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}

theorem progress_stop (hm : 250 ≤ A.card) (ht : A.card < 500)
    (ha : IsZeroSumFree A) (limit : 2*(sums A id).card ≤ A.card*(A.card+1))
    (gen : AddSubgroup.closure (A : Set G) = ⊤) :
    ∃ B, landing A.card < B.card ∧ Route B A ∧ Lift.Progression B :=
  tested_descent (by unfold landing; omega) (by unfold landing; omega)
    (by omega) ha limit gen (run_test hm ht)

#print axioms run250
#print axioms run275
#print axioms run300
#print axioms run325
#print axioms run350
#print axioms run375
#print axioms run400
#print axioms run425
#print axioms run450
#print axioms run475
#print axioms run_test
#print axioms progress_stop

end Arxiv.«2612.03591».Threshold
