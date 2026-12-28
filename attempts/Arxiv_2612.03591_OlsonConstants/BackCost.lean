/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Terrain
public import Allowances

/-!
# Checking the endpoint at the smallest possible size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {c k h a b B L m v : ℕ}

theorem capped (bound : KernelBounds h a) : a ≤ headCap h := by
  have half := bound.1
  unfold headCap
  refine le_min (by omega) ?_
  split
  case isTrue he =>
    subst h
    have sq := small_square bound (by decide)
    have lt : a ≤ 5 := by
      by_contra! big
      nlinarith
    by_contra! gt
    have small := bound.2.2 (by decide)
    rw [show a = 5 by omega] at small
    exact (by decide : ¬ smallValue 5 ≤ 13) small
  apply Nat.le_sqrt.mpr
  split
  · exact small_square bound (by assumption)
  · exact bound.2.1

theorem capped_half (h : ℕ) : 2*headCap h ≤ h := by unfold headCap; omega

theorem bottom_le (size : 119 ≤ c) (short : 10*L*h < 13*c) : bottom h L ≤ c := by
  unfold bottom
  rw [mul_assoc] at short
  rw [mul_assoc]
  omega

theorem fee_mono (ha : a ≤ b) (hi : 2*b ≤ h) (le : k ≤ c) (B : ℤ) :
    Fee h a c B ≤ Fee h b k B := by
  have low : (a : ℤ) ≤ b := by omega
  have high : (b : ℤ)+a ≤ h := by omega
  have unit : (0 : ℤ) ≤ h-2*b := by omega
  have order : (k : ℤ) ≤ c := by omega
  have mul : ((h : ℤ)-2*b)*k ≤ ((h : ℤ)-2*a)*c :=
    mul_le_mul (by omega) order (by omega) (by omega)
  unfold Fee
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]

def Works (h c : ℕ) (B : ℤ) : Prop :=
  ∀ a, KernelBounds h a →
    (∀ m, 300 ≤ m → c ≤ m → Affordable m h a B) ∧
    ∀ v ≥ c, (ceilingAt v : ℤ) < (v : ℤ)^2-Fee h a c B

theorem charged (low : 119 ≤ k) (le : k ≤ c)
    (test : charging h k (headCap h) B = true) : Works h c B := by
  simp only [charging,decide_eq_true_eq] at test
  obtain ⟨_,cost,step⟩ := test
  intro a cap
  have less := capped cap
  have half := capped_half h
  refine ⟨fun m top high => affordable_mono
    (show max 300 k ≤ m by omega) less half le_rfl step,?_⟩
  intro v hv
  have fee := fee_mono less half le B
  have use : 5*ceilingAt v ≤ 3*(v+1)*(v+2) := Nat.mul_div_le _ _
  have use' : 5*(ceilingAt v : ℤ) ≤ 3*((v : ℤ)+1)*(v+2) := by exact_mod_cast use
  have kv : (k : ℤ) ≤ v := by omega
  have gap := mul_nonneg (sub_nonneg.mpr kv)
    (show 0 ≤ 2*((k : ℤ)+v)-9 by omega)
  nlinarith

#print axioms capped
#print axioms capped_half
#print axioms bottom_le
#print axioms fee_mono
#print axioms charged

end Arxiv.«2612.03591».Threshold
