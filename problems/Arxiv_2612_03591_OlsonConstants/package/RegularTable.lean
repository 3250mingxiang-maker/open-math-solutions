/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RegularTests

/-!
# Verification for positive products through 235
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 14000

theorem regularRange1 : ∀ j : Fin 1, regularColumn (j.val+1) = true := by
  decide +kernel

theorem regularRange2 : ∀ j : Fin 2, regularColumn (j.val+2) = true := by
  decide +kernel

theorem regularRange4 : ∀ j : Fin 3, regularColumn (j.val+4) = true := by
  decide +kernel

theorem regularRange7 : ∀ j : Fin 4, regularColumn (j.val+7) = true := by
  decide +kernel

theorem regularRange11 : ∀ j : Fin 5, regularColumn (j.val+11) = true := by
  decide +kernel

theorem regularRange16 : ∀ j : Fin 8, regularColumn (j.val+16) = true := by
  decide +kernel

theorem regularRange24 : ∀ j : Fin 16, regularColumn (j.val+24) = true := by
  decide +kernel

theorem regularRange40 : ∀ j : Fin 24, regularColumn (j.val+40) = true := by
  decide +kernel

theorem regularRange64 : ∀ j : Fin 36, regularColumn (j.val+64) = true := by
  decide +kernel

theorem regularRange100 : ∀ j : Fin 50, regularColumn (j.val+100) = true := by
  decide +kernel

theorem regularRange150 : ∀ j : Fin 50, regularColumn (j.val+150) = true := by
  decide +kernel

theorem regularRange200 : ∀ j : Fin 36, regularColumn (j.val+200) = true := by
  decide +kernel

theorem checked_regular {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L) (bound : L*h ≤ 235) :
    regularPack h L = true := by
  apply regular_member ph pl bound
  by_cases high1 : h < 2
  · have test := regularRange1 ⟨h-1,by omega⟩
    change regularColumn (h-1+1) = true at test
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at test
  by_cases high2 : h < 4
  · have test := regularRange2 ⟨h-2,by omega⟩
    change regularColumn (h-2+2) = true at test
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ h)] at test
  by_cases high4 : h < 7
  · have test := regularRange4 ⟨h-4,by omega⟩
    change regularColumn (h-4+4) = true at test
    rwa [Nat.sub_add_cancel (by omega : 4 ≤ h)] at test
  by_cases high7 : h < 11
  · have test := regularRange7 ⟨h-7,by omega⟩
    change regularColumn (h-7+7) = true at test
    rwa [Nat.sub_add_cancel (by omega : 7 ≤ h)] at test
  by_cases high11 : h < 16
  · have test := regularRange11 ⟨h-11,by omega⟩
    change regularColumn (h-11+11) = true at test
    rwa [Nat.sub_add_cancel (by omega : 11 ≤ h)] at test
  by_cases high16 : h < 24
  · have test := regularRange16 ⟨h-16,by omega⟩
    change regularColumn (h-16+16) = true at test
    rwa [Nat.sub_add_cancel (by omega : 16 ≤ h)] at test
  by_cases high24 : h < 40
  · have test := regularRange24 ⟨h-24,by omega⟩
    change regularColumn (h-24+24) = true at test
    rwa [Nat.sub_add_cancel (by omega : 24 ≤ h)] at test
  by_cases high40 : h < 64
  · have test := regularRange40 ⟨h-40,by omega⟩
    change regularColumn (h-40+40) = true at test
    rwa [Nat.sub_add_cancel (by omega : 40 ≤ h)] at test
  by_cases high64 : h < 100
  · have test := regularRange64 ⟨h-64,by omega⟩
    change regularColumn (h-64+64) = true at test
    rwa [Nat.sub_add_cancel (by omega : 64 ≤ h)] at test
  by_cases high100 : h < 150
  · have test := regularRange100 ⟨h-100,by omega⟩
    change regularColumn (h-100+100) = true at test
    rwa [Nat.sub_add_cancel (by omega : 100 ≤ h)] at test
  by_cases high150 : h < 200
  · have test := regularRange150 ⟨h-150,by omega⟩
    change regularColumn (h-150+150) = true at test
    rwa [Nat.sub_add_cancel (by omega : 150 ≤ h)] at test
  by_cases high200 : h < 236
  · have test := regularRange200 ⟨h-200,by omega⟩
    change regularColumn (h-200+200) = true at test
    rwa [Nat.sub_add_cancel (by omega : 200 ≤ h)] at test
  have le := Nat.mul_le_mul_right h pl
  omega

#print axioms regularRange1
#print axioms regularRange2
#print axioms regularRange4
#print axioms regularRange7
#print axioms regularRange11
#print axioms regularRange16
#print axioms regularRange24
#print axioms regularRange40
#print axioms regularRange64
#print axioms regularRange100
#print axioms regularRange150
#print axioms regularRange200
#print axioms checked_regular

end Arxiv.«2612.03591».Threshold
