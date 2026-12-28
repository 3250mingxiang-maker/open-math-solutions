/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Terrain

/-!
# Checking all positive parameters with product at most 649
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem columns1 : ∀ j : Fin 1, columnTest (j.val+1) = true := by
  decide +kernel

theorem columns2 : ∀ j : Fin 3, columnTest (j.val+2) = true := by
  decide +kernel

theorem columns5 : ∀ j : Fin 5, columnTest (j.val+5) = true := by
  decide +kernel

theorem columns10 : ∀ j : Fin 10, columnTest (j.val+10) = true := by
  decide +kernel

theorem columns20 : ∀ j : Fin 20, columnTest (j.val+20) = true := by
  decide +kernel

theorem columns40 : ∀ j : Fin 40, columnTest (j.val+40) = true := by
  decide +kernel

theorem columns80 : ∀ j : Fin 50, columnTest (j.val+80) = true := by
  decide +kernel

theorem columns130 : ∀ j : Fin 70, columnTest (j.val+130) = true := by
  decide +kernel

theorem columns200 : ∀ j : Fin 100, columnTest (j.val+200) = true := by
  decide +kernel

theorem columns300 : ∀ j : Fin 150, columnTest (j.val+300) = true := by
  decide +kernel

theorem columns450 : ∀ j : Fin 200, columnTest (j.val+450) = true := by
  decide +kernel

theorem verified_layout {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L) (bound : L*h ≤ 649) :
    layoutTest h L = true := by
  apply column_member ph pl bound
  by_cases high1 : h < 2
  · have test := columns1 ⟨h-1,by omega⟩
    change columnTest (h-1+1) = true at test
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at test
  by_cases high2 : h < 5
  · have test := columns2 ⟨h-2,by omega⟩
    change columnTest (h-2+2) = true at test
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ h)] at test
  by_cases high5 : h < 10
  · have test := columns5 ⟨h-5,by omega⟩
    change columnTest (h-5+5) = true at test
    rwa [Nat.sub_add_cancel (by omega : 5 ≤ h)] at test
  by_cases high10 : h < 20
  · have test := columns10 ⟨h-10,by omega⟩
    change columnTest (h-10+10) = true at test
    rwa [Nat.sub_add_cancel (by omega : 10 ≤ h)] at test
  by_cases high20 : h < 40
  · have test := columns20 ⟨h-20,by omega⟩
    change columnTest (h-20+20) = true at test
    rwa [Nat.sub_add_cancel (by omega : 20 ≤ h)] at test
  by_cases high40 : h < 80
  · have test := columns40 ⟨h-40,by omega⟩
    change columnTest (h-40+40) = true at test
    rwa [Nat.sub_add_cancel (by omega : 40 ≤ h)] at test
  by_cases high80 : h < 130
  · have test := columns80 ⟨h-80,by omega⟩
    change columnTest (h-80+80) = true at test
    rwa [Nat.sub_add_cancel (by omega : 80 ≤ h)] at test
  by_cases high130 : h < 200
  · have test := columns130 ⟨h-130,by omega⟩
    change columnTest (h-130+130) = true at test
    rwa [Nat.sub_add_cancel (by omega : 130 ≤ h)] at test
  by_cases high200 : h < 300
  · have test := columns200 ⟨h-200,by omega⟩
    change columnTest (h-200+200) = true at test
    rwa [Nat.sub_add_cancel (by omega : 200 ≤ h)] at test
  by_cases high300 : h < 450
  · have test := columns300 ⟨h-300,by omega⟩
    change columnTest (h-300+300) = true at test
    rwa [Nat.sub_add_cancel (by omega : 300 ≤ h)] at test
  by_cases high450 : h < 650
  · have test := columns450 ⟨h-450,by omega⟩
    change columnTest (h-450+450) = true at test
    rwa [Nat.sub_add_cancel (by omega : 450 ≤ h)] at test
  have le := Nat.mul_le_mul_right h pl
  omega

#print axioms columns1
#print axioms columns2
#print axioms columns5
#print axioms columns10
#print axioms columns20
#print axioms columns40
#print axioms columns80
#print axioms columns130
#print axioms columns200
#print axioms columns300
#print axioms columns450
#print axioms verified_layout

end Arxiv.«2612.03591».Threshold
