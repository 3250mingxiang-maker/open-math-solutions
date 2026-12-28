/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Endpoints
public import Exceptional
public import Pairs

/-!
# Numerical consequences of the three saturated endpoint tests
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {h a m q M : ℕ} {W : ℤ}

def EndFacts (h q M : ℕ) (W : ℤ) : Prop :=
  (h = 1 ∧ W ≤ q+1 ∧ W-1 ≤ M) ∨
  ((h = 3 ∨ h = 5) ∧ W ≤ q ∧ (h : ℤ)*(W-1)+1 ≤ M) ∨
  ((h = 2 ∨ h = 4 ∨ h = 6 ∨ h = 7 ∨ h = 9) ∧ W < q ∧ (h : ℤ)*(W+1) ≤ M)

def Cheap (m h a : ℕ) (W : ℤ) : Prop :=
  (m : ℤ)^2 + (h-2*(a : ℤ))*m - a*(h-(a : ℤ)) ≤ 2*h*W

theorem terminal_support (hm : 20 ≤ m) (sat : h/2 = a)
    (cost : Cheap m h a W) (ends : EndFacts h q M W) :
    m*m/2+2 ≤ M := by
  subst a
  unfold Cheap at cost
  have le : (m : ℤ)^2 + 3 ≤ 2*M := by
    rcases ends with ⟨rfl,_,bound⟩|⟨rfl|rfl,_,bound⟩|⟨rfl|rfl|rfl|rfl|rfl,_,bound⟩ <;>
      norm_num at cost bound <;> nlinarith
  rw [sq] at le
  omega

theorem terminal_odd (sat : h/2 = a) (odd : Odd (h*q))
    (cost : Cheap m h a W) (ends : EndFacts h q M W) (small : 2*(h*q)+4 ≤ m*(m+1)) :
    h = 5 ∧ W ≤ q := by
  subst a
  unfold Cheap at cost
  obtain ⟨k,hk⟩ := odd
  have high : 2*(h : ℤ)*q+4 ≤ (m : ℤ)*(m+1) := by
    rw [mul_assoc]
    exact_mod_cast small
  rcases ends with ⟨rfl,up,_⟩|⟨rfl|rfl,up,_⟩|⟨rfl|rfl|rfl|rfl|rfl,up,_⟩
  · norm_num at cost high; nlinarith
  · norm_num at cost high; nlinarith
  · exact ⟨rfl,up⟩
  · omega
  · omega
  · omega
  · norm_num at cost high; nlinarith
  · norm_num at cost high; nlinarith

theorem five_arithmetic {s r w : ℕ} (hr : r < 5) (eq : m = 2+5*s+r)
    (hm : 20 ≤ m) (cost : 5*s*(s+1)+2*(s+1)*r ≤ 2*w)
    (top : w ≤ q) (small : 2*(5*q)+4 ≤ m*(m+1)) :
    1 ≤ s ∧ r = 0 ∧ w = q ∧ 2*q = 5*s*(s+1) := by
  have zero : r = 0 := by
    subst m
    interval_cases r <;> first | rfl | nlinarith
  subst r
  have bound : 2*q ≤ 5*s*(s+1) := by
    by_contra! h
    rw [eq] at small
    nlinarith [show 5*s*(s+1)+1 ≤ 2*q by omega]
  rw [mul_zero,add_zero] at cost
  omega

#print axioms terminal_support
#print axioms terminal_odd
#print axioms five_arithmetic

end Arxiv.«2612.03591».Threshold
