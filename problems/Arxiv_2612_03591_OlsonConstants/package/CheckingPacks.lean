/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PackTests

/-!
# All positive parameters with product through 389
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

set_option maxHeartbeats 14000000
set_option maxRecDepth 14000

theorem packedRange1 : ∀ j : Fin 1, packedColumn (j.val+1) = true := by
  decide +kernel

theorem packedRange2 : ∀ j : Fin 2, packedColumn (j.val+2) = true := by
  decide +kernel

theorem packedRange4 : ∀ j : Fin 3, packedColumn (j.val+4) = true := by
  decide +kernel

theorem packedRange7 : ∀ j : Fin 4, packedColumn (j.val+7) = true := by
  decide +kernel

theorem packedRange11 : ∀ j : Fin 5, packedColumn (j.val+11) = true := by
  decide +kernel

theorem packedRange16 : ∀ j : Fin 8, packedColumn (j.val+16) = true := by
  decide +kernel

theorem packedRange24 : ∀ j : Fin 16, packedColumn (j.val+24) = true := by
  decide +kernel

theorem packedRange40 : ∀ j : Fin 24, packedColumn (j.val+40) = true := by
  decide +kernel

theorem packedRange64 : ∀ j : Fin 36, packedColumn (j.val+64) = true := by
  decide +kernel

theorem packedRange100 : ∀ j : Fin 50, packedColumn (j.val+100) = true := by
  decide +kernel

theorem packedRange150 : ∀ j : Fin 80, packedColumn (j.val+150) = true := by
  decide +kernel

theorem packedRange230 : ∀ j : Fin 70, packedColumn (j.val+230) = true := by
  decide +kernel

theorem packedRange300 : ∀ j : Fin 90, packedColumn (j.val+300) = true := by
  decide +kernel

theorem checked_pack {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L) (bound : L*h ≤ 389) :
    packTest 141 h L (baseSize h L) = true := by
  apply packed_member ph pl bound
  by_cases high1 : h < 2
  · have test := packedRange1 ⟨h-1,by omega⟩
    change packedColumn (h-1+1) = true at test
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at test
  by_cases high2 : h < 4
  · have test := packedRange2 ⟨h-2,by omega⟩
    change packedColumn (h-2+2) = true at test
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ h)] at test
  by_cases high4 : h < 7
  · have test := packedRange4 ⟨h-4,by omega⟩
    change packedColumn (h-4+4) = true at test
    rwa [Nat.sub_add_cancel (by omega : 4 ≤ h)] at test
  by_cases high7 : h < 11
  · have test := packedRange7 ⟨h-7,by omega⟩
    change packedColumn (h-7+7) = true at test
    rwa [Nat.sub_add_cancel (by omega : 7 ≤ h)] at test
  by_cases high11 : h < 16
  · have test := packedRange11 ⟨h-11,by omega⟩
    change packedColumn (h-11+11) = true at test
    rwa [Nat.sub_add_cancel (by omega : 11 ≤ h)] at test
  by_cases high16 : h < 24
  · have test := packedRange16 ⟨h-16,by omega⟩
    change packedColumn (h-16+16) = true at test
    rwa [Nat.sub_add_cancel (by omega : 16 ≤ h)] at test
  by_cases high24 : h < 40
  · have test := packedRange24 ⟨h-24,by omega⟩
    change packedColumn (h-24+24) = true at test
    rwa [Nat.sub_add_cancel (by omega : 24 ≤ h)] at test
  by_cases high40 : h < 64
  · have test := packedRange40 ⟨h-40,by omega⟩
    change packedColumn (h-40+40) = true at test
    rwa [Nat.sub_add_cancel (by omega : 40 ≤ h)] at test
  by_cases high64 : h < 100
  · have test := packedRange64 ⟨h-64,by omega⟩
    change packedColumn (h-64+64) = true at test
    rwa [Nat.sub_add_cancel (by omega : 64 ≤ h)] at test
  by_cases high100 : h < 150
  · have test := packedRange100 ⟨h-100,by omega⟩
    change packedColumn (h-100+100) = true at test
    rwa [Nat.sub_add_cancel (by omega : 100 ≤ h)] at test
  by_cases high150 : h < 230
  · have test := packedRange150 ⟨h-150,by omega⟩
    change packedColumn (h-150+150) = true at test
    rwa [Nat.sub_add_cancel (by omega : 150 ≤ h)] at test
  by_cases high230 : h < 300
  · have test := packedRange230 ⟨h-230,by omega⟩
    change packedColumn (h-230+230) = true at test
    rwa [Nat.sub_add_cancel (by omega : 230 ≤ h)] at test
  by_cases high300 : h < 390
  · have test := packedRange300 ⟨h-300,by omega⟩
    change packedColumn (h-300+300) = true at test
    rwa [Nat.sub_add_cancel (by omega : 300 ≤ h)] at test
  have le := Nat.mul_le_mul_right h pl
  omega

#print axioms packedRange1
#print axioms packedRange2
#print axioms packedRange4
#print axioms packedRange7
#print axioms packedRange11
#print axioms packedRange16
#print axioms packedRange24
#print axioms packedRange40
#print axioms packedRange64
#print axioms packedRange100
#print axioms packedRange150
#print axioms packedRange230
#print axioms packedRange300
#print axioms checked_pack

end Arxiv.«2612.03591».Threshold
