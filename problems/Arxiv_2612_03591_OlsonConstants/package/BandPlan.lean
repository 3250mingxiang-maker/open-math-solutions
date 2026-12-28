/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Refinement

/-!
# A smaller choice of bands for kernel sizes through 23
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {m h s t u a d K : ℕ} {W : ℤ}

/-- The initial interval for the paired construction at small kernel size. -/
structure Slicer (m h u s t : ℕ) : Prop where
  pos : 0 < h
  top : h ≤ 23
  large : 250 ≤ m
  lower : 12 ≤ t*h
  upper : t*h ≤ 11+h
  last : 12 ≤ h → t = 1
  small : s*h ≤ 100
  enough : 4*t+10/h ≤ s
  reach : s ≤ u
  space : 7*m ≤ (s+1)*(u*h-s*h-10)*h

def depthAt (m h : ℕ) : ℕ := (m-h-1)/(2*h)

def sliceTest (m h : ℕ) : Bool :=
  let t := 11/h+1
  let s := 4*t+10/h
  let u := depthAt m h
  decide (12 ≤ t*h ∧ t*h ≤ 11+h ∧ (12 ≤ h → t = 1) ∧ s*h ≤ 100 ∧ s ≤ u ∧
    7*m ≤ (s+1)*(u*h-s*h-10)*h)

set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

theorem slice_tests : ∀ i : Fin 200, ∀ j : Fin 23, sliceTest (i.val+300) (j.val+1) = true := by
  decide +kernel

theorem slicer (hm : 300 ≤ m) (ht : m < 500) (pos : 0 < h) (small : h ≤ 23) :
    Slicer m h (depthAt m h) (4*(11/h+1)+10/h) (11/h+1) := by
  have test := slice_tests ⟨m-300,by omega⟩ ⟨h-1,by omega⟩
  change sliceTest (m-300+300) (h-1+1) = true at test
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel pos] at test
  simp only [sliceTest,decide_eq_true_eq] at test
  obtain ⟨lo,up,last,high,lt,step⟩ := test
  exact ⟨pos,small,by omega,lo,up,last,high,le_rfl,lt,step⟩

theorem slicer_space (cut : Slicer m h u s t) (maxi : h*K ≤ 7*m)
    (count : u*h ≤ s*h+d+10) : K ≤ (s+1)*d := by
  apply le_of_mul_le_mul_right _ cut.pos
  rw [mul_comm K]
  exact (maxi.trans cut.space).trans (Nat.mul_le_mul_right h (Nat.mul_le_mul_left _ (by omega)))

theorem slicer_overflow (cut : Slicer m h u s t) (first : s < d)
    (count : (d-1)*h ≤ s*h+a+10) :
    d+4*t ≤ 2*s+1+a := by
  have le : d-1 ≤ s+a+10/h := by
    have lo : a ≤ a*h := Nat.le_mul_of_pos_right _ cut.pos
    have he : d-1-(s+a) ≤ 10/h := by
      rw [Nat.le_div_iff_mul_le cut.pos,Nat.sub_mul]
      have h : (d-1)*h ≤ (s+a)*h+10 := by nlinarith
      omega
    omega
  have := cut.enough
  omega

theorem slicer_mid {W : ℤ} (cut : Slicer m h u s t) (cap : 2*a ≤ h)
    (cheap : Cheap m h a W) : 2*((s*h : ℕ) : ℤ)*s ≤ W := by
  have hs := cut.small
  have hi := cut.top
  have hm := cut.large
  have hh : (h : ℤ)^2 ≤ 23^2 := pow_le_pow_left₀ (by omega) (by omega) _
  have ht : ((s : ℤ)*h)^2 ≤ 100^2 := pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hs) _
  have hl := mul_nonneg (show 0 ≤ (h : ℤ)-2*a by omega) (Int.natCast_nonneg m)
  have mm : (250 : ℤ)^2 ≤ (m : ℤ)^2 := pow_le_pow_left₀ (by decide) (by omega) _
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < h by exact_mod_cast cut.pos)
  push_cast
  unfold Cheap at cheap
  nlinarith [sq_nonneg ((h : ℤ)-2*a)]

#print axioms slice_tests
#print axioms slicer
#print axioms slicer_space
#print axioms slicer_overflow
#print axioms slicer_mid

end Arxiv.«2612.03591».Threshold
