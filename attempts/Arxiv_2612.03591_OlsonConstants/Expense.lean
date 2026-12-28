/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Deficit

/-!
# Two bounds for the number of displaced slots
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {h a c m J t R u s : ℕ} {W P B : ℤ}

theorem deviation (hm : 500 ≤ m) (le : c ≤ m) (hi : h ≤ 26)
    (upper : Upper m h a W B) (low : Cheap m h a P)
    (eq : W = P + J) (size : EndpointSize h c B) :
    2*h*J ≤ 11*m := by
  have hu := (subtract_cost upper low eq (Nat.zero_le _)).1
  have hs := size.2.1 (by omega)
  have hh : (h : ℤ)^2 ≤ 26^2 := pow_le_pow_left₀ (by omega) (by omega) _
  unfold Fee at hu
  simp only [Nat.cast_zero,mul_zero,sub_zero,add_zero] at hu
  have bound : 2*(h : ℤ)*J ≤ 11*m := by
    nlinarith [sq_nonneg ((h : ℤ)-2*a)]
  exact_mod_cast bound

theorem narrow_deviation (hm : 500 ≤ m) (hi : h ≤ 26) (small : t*h ≤ 19+h)
    (last : 20 ≤ h → t = 1)
    (upper : Upper m h a W (2*t+1)) (low : Cheap m h a P) (eq : W = P + J) :
    h/2 = a ∧ 2*h*J < m := by
  obtain ⟨hu,miss⟩ := subtract_cost upper low eq (Nat.zero_le _)
  have hh : (h : ℤ)^2 ≤ 26^2 := pow_le_pow_left₀ (by omega) (by omega) _
  have ht : (t : ℤ)*h ≤ 19+h := by exact_mod_cast small
  have hl : (4*(2*(t : ℤ)+1)-2)*h+(a : ℤ)*(h-a)+2 < m := by
    by_cases high : 20 ≤ h
    · rw [last high]
      norm_num
      nlinarith [sq_nonneg ((h : ℤ)-2*a)]
    have hh' : (h : ℤ)^2 ≤ 19^2 := pow_le_pow_left₀ (by omega) (by omega) _
    nlinarith [sq_nonneg ((h : ℤ)-2*a)]
  have hp : 0 ≤ 2*(h : ℤ)*J := by positivity
  unfold Fee at hu
  simp only [Nat.cast_zero,mul_zero,sub_zero,add_zero] at hu
  constructor
  · by_contra h
    linarith [miss h]
  · have hu' : 2*(h : ℤ)*J < m := by linarith
    exact_mod_cast hu'

theorem room_at_reference (hm : 500 ≤ m) (hi : h ≤ 26)
    (ha : 2*a ≤ h) (num : m ≤ h*R+a) (cut : 100*(u*h) ≤ 37*m+100*h) :
    u < R ∧ 11*m < 20*(R-u)*h := by
  have lt : u < R := by
    by_contra! he
    nlinarith [Nat.mul_le_mul_right h he]
  refine ⟨lt,?_⟩
  have hr := Nat.sub_add_cancel lt.le
  nlinarith [congrArg (fun x => x*h) hr]

theorem first_omissions (hm : 500 ≤ m) (hi : h ≤ 26)
    (ha : 2*a ≤ h) (num : m ≤ h*R+a) (cut : 100*(u*h) ≤ 37*m+100*h)
    (loss : 2*h*J ≤ 11*m) : u < R ∧ J/(R-u) ≤ 9 := by
  obtain ⟨lt,bound⟩ := room_at_reference hm hi ha num cut
  refine ⟨lt,?_⟩
  by_contra! H
  have he := (Nat.le_div_iff_mul_le (show 0 < R-u by omega)).mp (show 10 ≤ J/(R-u) by omega)
  nlinarith [Nat.mul_le_mul_right h he]

theorem no_omissions (hm : 500 ≤ m) (hi : h ≤ 26)
    (ha : 2*a ≤ h) (num : m ≤ h*R+a) (cut : 100*(u*h) ≤ 37*m+100*h)
    (loss : 2*h*J < m) : u < R ∧ J/(R-u) = 0 := by
  obtain ⟨lt,bound⟩ := room_at_reference hm hi ha num cut
  exact ⟨lt,Nat.div_eq_of_lt (by
    by_contra! H
    nlinarith [Nat.mul_le_mul_right h H])⟩

theorem max_height (hm : 500 ≤ m) (hi : h ≤ 26) (num : h*R ≤ m+h)
    (loss : 2*h*J ≤ 11*m) : h*(R+J) ≤ 7*m := by nlinarith

#print axioms deviation
#print axioms narrow_deviation
#print axioms room_at_reference
#print axioms first_omissions
#print axioms no_omissions
#print axioms max_height

end Arxiv.«2612.03591».Threshold
