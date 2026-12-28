/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Narrower

/-!
# Accounting for the kernel terms in the upper bound on excess weight
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def excess (m h a : ℕ) (B : ℤ) : ℤ :=
  (4*B-2)*h+(a : ℤ)*(h-a)+2-((h-(2*a+1) : ℕ) : ℤ)*m

def Affordable (m h a : ℕ) (B : ℤ) : Prop :=
  excess m h a B < 0 ∨ (5*h < m ∧ excess m h a B ≤ 11*m)

variable {m c h a b J : ℕ} {W P B D : ℤ}

theorem excess_limit (upper : Upper m h a W B) (low : Cheap m h a P)
    (eq : W = P + J) : 2*(h : ℤ)*J ≤ excess m h a B := by
  obtain ⟨d,hd,hs,hu⟩ := upper
  have low' : ((h-(2*a+1) : ℕ) : ℤ) ≤ (h : ℤ)-2*a-d := by omega
  unfold Cheap at low
  unfold excess
  nlinarith [mul_le_mul_of_nonneg_right low' (Int.natCast_nonneg m),
    congrArg (fun x => (h : ℤ)*x) eq]

theorem affordable_limit (size : Affordable m h a B) (upper : Upper m h a W B)
    (low : Cheap m h a P) (eq : W = P + J) : 5*h < m ∧ 2*h*J ≤ 11*m := by
  have hi := excess_limit upper low eq
  rcases size with neg|⟨small,cap⟩
  · have : 0 ≤ 2*(h : ℤ)*J := by positivity
    omega
  exact ⟨small,by exact_mod_cast hi.trans cap⟩

theorem excess_mono (smaller : c ≤ m) (less : a ≤ b) (cap : 2*b ≤ h)
    (endpoint : B ≤ D) : excess m h a B ≤ excess c h b D := by
  have lo : (a : ℤ) ≤ b := by omega
  have high : (b : ℤ)+a ≤ h := by omega
  have rev : ((h-(2*b+1) : ℕ) : ℤ)*c ≤ ((h-(2*a+1) : ℕ) : ℤ)*m := by
    exact_mod_cast Nat.mul_le_mul (show h-(2*b+1) ≤ h-(2*a+1) by omega) smaller
  unfold excess
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr high),
    mul_le_mul_of_nonneg_right endpoint (Int.natCast_nonneg h)]

theorem affordable_mono (smaller : c ≤ m) (less : a ≤ b) (cap : 2*b ≤ h)
    (endpoint : B ≤ D) (old : Affordable c h b D) : Affordable m h a B := by
  have := excess_mono smaller less cap endpoint
  unfold Affordable at *
  omega

#print axioms excess_limit
#print axioms affordable_limit
#print axioms excess_mono
#print axioms affordable_mono

end Arxiv.«2612.03591».Threshold
