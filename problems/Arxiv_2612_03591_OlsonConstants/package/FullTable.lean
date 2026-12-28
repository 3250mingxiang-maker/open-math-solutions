/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FullTests

/-!
# Arithmetic for wider progressions through product 285
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 14000

theorem fullRange1 : ∀ j : Fin 1, fullColumn (j.val+1) = true := by
  decide +kernel

theorem fullRange2 : ∀ j : Fin 2, fullColumn (j.val+2) = true := by
  decide +kernel

theorem fullRange4 : ∀ j : Fin 3, fullColumn (j.val+4) = true := by
  decide +kernel

theorem fullRange7 : ∀ j : Fin 4, fullColumn (j.val+7) = true := by
  decide +kernel

theorem fullRange11 : ∀ j : Fin 5, fullColumn (j.val+11) = true := by
  decide +kernel

theorem fullRange16 : ∀ j : Fin 8, fullColumn (j.val+16) = true := by
  decide +kernel

theorem fullRange24 : ∀ j : Fin 16, fullColumn (j.val+24) = true := by
  decide +kernel

theorem fullRange40 : ∀ j : Fin 24, fullColumn (j.val+40) = true := by
  decide +kernel

theorem fullRange64 : ∀ j : Fin 36, fullColumn (j.val+64) = true := by
  decide +kernel

theorem fullRange100 : ∀ j : Fin 50, fullColumn (j.val+100) = true := by
  decide +kernel

theorem fullRange150 : ∀ j : Fin 80, fullColumn (j.val+150) = true := by
  decide +kernel

theorem fullRange230 : ∀ j : Fin 56, fullColumn (j.val+230) = true := by
  decide +kernel

theorem checked_full {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L) (bound : L*h ≤ 285) :
    fullPack 187 h L (fullSize h L) = true := by
  apply full_member ph pl bound
  by_cases high1 : h < 2
  · have test := fullRange1 ⟨h-1,by omega⟩
    change fullColumn (h-1+1) = true at test
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at test
  by_cases high2 : h < 4
  · have test := fullRange2 ⟨h-2,by omega⟩
    change fullColumn (h-2+2) = true at test
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ h)] at test
  by_cases high4 : h < 7
  · have test := fullRange4 ⟨h-4,by omega⟩
    change fullColumn (h-4+4) = true at test
    rwa [Nat.sub_add_cancel (by omega : 4 ≤ h)] at test
  by_cases high7 : h < 11
  · have test := fullRange7 ⟨h-7,by omega⟩
    change fullColumn (h-7+7) = true at test
    rwa [Nat.sub_add_cancel (by omega : 7 ≤ h)] at test
  by_cases high11 : h < 16
  · have test := fullRange11 ⟨h-11,by omega⟩
    change fullColumn (h-11+11) = true at test
    rwa [Nat.sub_add_cancel (by omega : 11 ≤ h)] at test
  by_cases high16 : h < 24
  · have test := fullRange16 ⟨h-16,by omega⟩
    change fullColumn (h-16+16) = true at test
    rwa [Nat.sub_add_cancel (by omega : 16 ≤ h)] at test
  by_cases high24 : h < 40
  · have test := fullRange24 ⟨h-24,by omega⟩
    change fullColumn (h-24+24) = true at test
    rwa [Nat.sub_add_cancel (by omega : 24 ≤ h)] at test
  by_cases high40 : h < 64
  · have test := fullRange40 ⟨h-40,by omega⟩
    change fullColumn (h-40+40) = true at test
    rwa [Nat.sub_add_cancel (by omega : 40 ≤ h)] at test
  by_cases high64 : h < 100
  · have test := fullRange64 ⟨h-64,by omega⟩
    change fullColumn (h-64+64) = true at test
    rwa [Nat.sub_add_cancel (by omega : 64 ≤ h)] at test
  by_cases high100 : h < 150
  · have test := fullRange100 ⟨h-100,by omega⟩
    change fullColumn (h-100+100) = true at test
    rwa [Nat.sub_add_cancel (by omega : 100 ≤ h)] at test
  by_cases high150 : h < 230
  · have test := fullRange150 ⟨h-150,by omega⟩
    change fullColumn (h-150+150) = true at test
    rwa [Nat.sub_add_cancel (by omega : 150 ≤ h)] at test
  by_cases high230 : h < 286
  · have test := fullRange230 ⟨h-230,by omega⟩
    change fullColumn (h-230+230) = true at test
    rwa [Nat.sub_add_cancel (by omega : 230 ≤ h)] at test
  have le := Nat.mul_le_mul_right h pl
  omega

#print axioms fullRange1
#print axioms fullRange2
#print axioms fullRange4
#print axioms fullRange7
#print axioms fullRange11
#print axioms fullRange16
#print axioms fullRange24
#print axioms fullRange40
#print axioms fullRange64
#print axioms fullRange100
#print axioms fullRange150
#print axioms fullRange230
#print axioms checked_full

end Arxiv.«2612.03591».Threshold
