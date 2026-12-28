/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TrialCurve

/-!
# Kernel evaluation of the 249 support schedules
-/

@[expose] public section

namespace Arxiv.«2612.03591».Tariffs

open Finset Support Moment Growth

set_option maxHeartbeats 22000000
set_option maxRecDepth 18000

theorem trials2 : ∀ i : Fin 18, trial (i.val+2) = true := by
  decide +kernel

theorem trials20 : ∀ i : Fin 25, trial (i.val+20) = true := by
  decide +kernel

theorem trials45 : ∀ i : Fin 25, trial (i.val+45) = true := by
  decide +kernel

theorem trials70 : ∀ i : Fin 25, trial (i.val+70) = true := by
  decide +kernel

theorem trials95 : ∀ i : Fin 25, trial (i.val+95) = true := by
  decide +kernel

theorem trials120 : ∀ i : Fin 25, trial (i.val+120) = true := by
  decide +kernel

theorem trials145 : ∀ i : Fin 25, trial (i.val+145) = true := by
  decide +kernel

theorem trials170 : ∀ i : Fin 20, trial (i.val+170) = true := by
  decide +kernel

theorem trials190 : ∀ i : Fin 20, trial (i.val+190) = true := by
  decide +kernel

theorem trials210 : ∀ i : Fin 20, trial (i.val+210) = true := by
  decide +kernel

theorem trials230 : ∀ i : Fin 21, trial (i.val+230) = true := by
  decide +kernel

theorem trial_ok {m : ℕ} (low : 2 ≤ m) (high : m < 251) : trial m = true := by
  by_cases hi2 : m < 20
  · have check := trials2 ⟨m-2,by omega⟩
    change trial (m-2+2) = true at check
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ m)] at check
  by_cases hi20 : m < 45
  · have check := trials20 ⟨m-20,by omega⟩
    change trial (m-20+20) = true at check
    rwa [Nat.sub_add_cancel (by omega : 20 ≤ m)] at check
  by_cases hi45 : m < 70
  · have check := trials45 ⟨m-45,by omega⟩
    change trial (m-45+45) = true at check
    rwa [Nat.sub_add_cancel (by omega : 45 ≤ m)] at check
  by_cases hi70 : m < 95
  · have check := trials70 ⟨m-70,by omega⟩
    change trial (m-70+70) = true at check
    rwa [Nat.sub_add_cancel (by omega : 70 ≤ m)] at check
  by_cases hi95 : m < 120
  · have check := trials95 ⟨m-95,by omega⟩
    change trial (m-95+95) = true at check
    rwa [Nat.sub_add_cancel (by omega : 95 ≤ m)] at check
  by_cases hi120 : m < 145
  · have check := trials120 ⟨m-120,by omega⟩
    change trial (m-120+120) = true at check
    rwa [Nat.sub_add_cancel (by omega : 120 ≤ m)] at check
  by_cases hi145 : m < 170
  · have check := trials145 ⟨m-145,by omega⟩
    change trial (m-145+145) = true at check
    rwa [Nat.sub_add_cancel (by omega : 145 ≤ m)] at check
  by_cases hi170 : m < 190
  · have check := trials170 ⟨m-170,by omega⟩
    change trial (m-170+170) = true at check
    rwa [Nat.sub_add_cancel (by omega : 170 ≤ m)] at check
  by_cases hi190 : m < 210
  · have check := trials190 ⟨m-190,by omega⟩
    change trial (m-190+190) = true at check
    rwa [Nat.sub_add_cancel (by omega : 190 ≤ m)] at check
  by_cases hi210 : m < 230
  · have check := trials210 ⟨m-210,by omega⟩
    change trial (m-210+210) = true at check
    rwa [Nat.sub_add_cancel (by omega : 210 ≤ m)] at check
  by_cases hi230 : m < 251
  · have check := trials230 ⟨m-230,by omega⟩
    change trial (m-230+230) = true at check
    rwa [Nat.sub_add_cancel (by omega : 230 ≤ m)] at check
  omega

#print axioms trials2
#print axioms trials20
#print axioms trials45
#print axioms trials70
#print axioms trials95
#print axioms trials120
#print axioms trials145
#print axioms trials170
#print axioms trials190
#print axioms trials210
#print axioms trials230
#print axioms trial_ok

end Arxiv.«2612.03591».Tariffs
