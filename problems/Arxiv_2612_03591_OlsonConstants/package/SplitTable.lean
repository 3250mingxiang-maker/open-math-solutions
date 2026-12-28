/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Combined

/-!
# The arithmetic for progressions with product through 255
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 14000

theorem splitRange1 : ∀ j : Fin 1, splitColumn (j.val+1) = true := by
  decide +kernel

theorem splitRange2 : ∀ j : Fin 2, splitColumn (j.val+2) = true := by
  decide +kernel

theorem splitRange4 : ∀ j : Fin 3, splitColumn (j.val+4) = true := by
  decide +kernel

theorem splitRange7 : ∀ j : Fin 4, splitColumn (j.val+7) = true := by
  decide +kernel

theorem splitRange11 : ∀ j : Fin 5, splitColumn (j.val+11) = true := by
  decide +kernel

theorem splitRange16 : ∀ j : Fin 8, splitColumn (j.val+16) = true := by
  decide +kernel

theorem splitRange24 : ∀ j : Fin 16, splitColumn (j.val+24) = true := by
  decide +kernel

theorem splitRange40 : ∀ j : Fin 24, splitColumn (j.val+40) = true := by
  decide +kernel

theorem splitRange64 : ∀ j : Fin 36, splitColumn (j.val+64) = true := by
  decide +kernel

theorem splitRange100 : ∀ j : Fin 50, splitColumn (j.val+100) = true := by
  decide +kernel

theorem splitRange150 : ∀ j : Fin 50, splitColumn (j.val+150) = true := by
  decide +kernel

theorem splitRange200 : ∀ j : Fin 56, splitColumn (j.val+200) = true := by
  decide +kernel

theorem checked_split {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L) (bound : L*h ≤ 255) :
    combinedPack 166 h L (splitSize h L) = true := by
  apply split_member ph pl bound
  by_cases high1 : h < 2
  · have test := splitRange1 ⟨h-1,by omega⟩
    change splitColumn (h-1+1) = true at test
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at test
  by_cases high2 : h < 4
  · have test := splitRange2 ⟨h-2,by omega⟩
    change splitColumn (h-2+2) = true at test
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ h)] at test
  by_cases high4 : h < 7
  · have test := splitRange4 ⟨h-4,by omega⟩
    change splitColumn (h-4+4) = true at test
    rwa [Nat.sub_add_cancel (by omega : 4 ≤ h)] at test
  by_cases high7 : h < 11
  · have test := splitRange7 ⟨h-7,by omega⟩
    change splitColumn (h-7+7) = true at test
    rwa [Nat.sub_add_cancel (by omega : 7 ≤ h)] at test
  by_cases high11 : h < 16
  · have test := splitRange11 ⟨h-11,by omega⟩
    change splitColumn (h-11+11) = true at test
    rwa [Nat.sub_add_cancel (by omega : 11 ≤ h)] at test
  by_cases high16 : h < 24
  · have test := splitRange16 ⟨h-16,by omega⟩
    change splitColumn (h-16+16) = true at test
    rwa [Nat.sub_add_cancel (by omega : 16 ≤ h)] at test
  by_cases high24 : h < 40
  · have test := splitRange24 ⟨h-24,by omega⟩
    change splitColumn (h-24+24) = true at test
    rwa [Nat.sub_add_cancel (by omega : 24 ≤ h)] at test
  by_cases high40 : h < 64
  · have test := splitRange40 ⟨h-40,by omega⟩
    change splitColumn (h-40+40) = true at test
    rwa [Nat.sub_add_cancel (by omega : 40 ≤ h)] at test
  by_cases high64 : h < 100
  · have test := splitRange64 ⟨h-64,by omega⟩
    change splitColumn (h-64+64) = true at test
    rwa [Nat.sub_add_cancel (by omega : 64 ≤ h)] at test
  by_cases high100 : h < 150
  · have test := splitRange100 ⟨h-100,by omega⟩
    change splitColumn (h-100+100) = true at test
    rwa [Nat.sub_add_cancel (by omega : 100 ≤ h)] at test
  by_cases high150 : h < 200
  · have test := splitRange150 ⟨h-150,by omega⟩
    change splitColumn (h-150+150) = true at test
    rwa [Nat.sub_add_cancel (by omega : 150 ≤ h)] at test
  by_cases high200 : h < 256
  · have test := splitRange200 ⟨h-200,by omega⟩
    change splitColumn (h-200+200) = true at test
    rwa [Nat.sub_add_cancel (by omega : 200 ≤ h)] at test
  have le := Nat.mul_le_mul_right h pl
  omega

#print axioms splitRange1
#print axioms splitRange2
#print axioms splitRange4
#print axioms splitRange7
#print axioms splitRange11
#print axioms splitRange16
#print axioms splitRange24
#print axioms splitRange40
#print axioms splitRange64
#print axioms splitRange100
#print axioms splitRange150
#print axioms splitRange200
#print axioms checked_split

end Arxiv.«2612.03591».Threshold
