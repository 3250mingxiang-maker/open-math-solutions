/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Expense

/-!
# Integer choices for the shorter interval and the remaining width
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {m h t s u d a K : ℕ}

structure Cut (m h u s t : ℕ) : Prop where
  pos : 0 < h
  top : h ≤ 26
  large : 500 ≤ m
  lower : 20 ≤ t*h
  upper : t*h ≤ 19+h
  last : 20 ≤ h → t = 1
  small : s*h ≤ 152
  large_s : 152 ≤ (s+1)*h
  enough : 4*t+9/h ≤ s
  early : 100*(u*h) ≤ 37*m+100*h
  late : 37*m ≤ 100*(u*h)

theorem cutting (hm : 500 ≤ m) (pos : 0 < h) (hi : h ≤ 26) :
    Cut m h (37*m/(100*h)+1) (152/h) (19/h+1) := by
  have h₁ : 19/h*h ≤ 19 := Nat.div_mul_le_self 19 h
  have h₂ : 19 < (19/h+1)*h := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have h₃ : 152 < (152/h+1)*h := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have hu : 37*m < (37*m/(100*h)+1)*(100*h) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  refine ⟨pos,hi,hm,by omega,by nlinarith,?_,Nat.div_mul_le_self _ _,h₃.le,?_,?_,by nlinarith⟩
  · intro high
    rw [Nat.div_eq_of_lt (by omega : 19 < h)]
  · rw [Nat.le_div_iff_mul_le pos]
    by_cases hsmall : h ≤ 16
    · nlinarith [Nat.div_mul_le_self 9 h]
    rw [Nat.div_eq_of_lt (by omega : 9 < h),add_zero]
    by_cases mid : h ≤ 19
    · have hh : 19/h ≤ 1 := by
        have : 19/h < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
        omega
      nlinarith [Nat.mul_le_mul_right h hh]
    rw [Nat.div_eq_of_lt (by omega : 19 < h)]
    omega
  · nlinarith [Nat.div_mul_le_self (37*m) (100*h)]

theorem cut_space (cut : Cut m h u s t) :
    s ≤ u ∧ 21*(u*h-s*h-9) ≥ m := by
  obtain ⟨pos,hi,hm,_,_,_,small,_,_,_,late⟩ := cut
  have below : s*h ≤ u*h := by nlinarith
  refine ⟨le_of_mul_le_mul_right below pos,?_⟩
  have h' : m+21*(s*h+9) ≤ 21*(u*h) := by nlinarith
  omega

theorem cut_width (cut : Cut m h u s t) (maxi : h*K ≤ 7*m)
    (count : u*h ≤ s*h+d+9) : K ≤ (s+1)*d := by
  apply le_of_mul_le_mul_left _ cut.pos
  have hd : m ≤ 21*d := by
    have := (cut_space cut).2
    omega
  nlinarith [Nat.mul_le_mul_right d cut.large_s]

theorem cut_overflow (cut : Cut m h u s t) (first : s < d)
    (count : (d-1)*h ≤ s*h+a+9) :
    d+4*t ≤ 2*s+1+a := by
  have le : d-1 ≤ s+a+9/h := by
    have lo : a ≤ a*h := Nat.le_mul_of_pos_right _ cut.pos
    have he : d-1-(s+a) ≤ 9/h := by
      rw [Nat.le_div_iff_mul_le cut.pos,Nat.sub_mul]
      have h : (d-1)*h ≤ (s+a)*h+9 := by nlinarith
      omega
    omega
  have := cut.enough
  omega

theorem seed_midpoint {W : ℤ} (cut : Cut m h u s t) (cap : 2*a ≤ h)
    (cheap : Cheap m h a W) : 2*((s*h : ℕ) : ℤ)*s ≤ W := by
  have hs := cut.small
  have hi := cut.top
  have hm := cut.large
  have hh : (h : ℤ)^2 ≤ 26^2 := pow_le_pow_left₀ (by omega) (by omega) _
  have ht : ((s : ℤ)*h)^2 ≤ 152^2 := pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hs) _
  have hl := mul_nonneg (show 0 ≤ (h : ℤ)-2*a by omega) (Int.natCast_nonneg m)
  have mm : (500 : ℤ)^2 ≤ (m : ℤ)^2 := pow_le_pow_left₀ (by decide) (by omega) _
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < h by exact_mod_cast cut.pos)
  push_cast
  unfold Cheap at cheap
  nlinarith [sq_nonneg ((h : ℤ)-2*a)]

#print axioms cutting
#print axioms cut_space
#print axioms cut_width
#print axioms cut_overflow
#print axioms seed_midpoint

end Arxiv.«2612.03591».Threshold
