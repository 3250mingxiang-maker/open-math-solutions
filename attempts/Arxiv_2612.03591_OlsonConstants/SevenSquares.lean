/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import QuotientFive

/-!
# Rounding and estimating the contributions at quotient order seven
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

variable {a b c d i j k p r s t : ℕ}

theorem one_of_seven (hi : i ≤ b) :
    ∃ r ≤ b, r%7 = i%7 ∧ b*b ≤ 4*(r*(b-r))+49 := by
  obtain ⟨r,hr,hmod,ha,hb⟩ : ∃ r ≤ b, r%7 = i%7 ∧ 2*r ≤ b+7 ∧ b ≤ 2*r+7 := by
    by_cases h : 2*i ≤ b
    · refine ⟨i+7*((b-2*i+7)/14),?_,?_,?_,?_⟩ <;> omega
    · refine ⟨i-7*((2*i-b+7)/14),?_,?_,?_,?_⟩ <;> omega
  refine ⟨r,hr,hmod,?_⟩
  zify [hr] at ha hb ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem three_sum_bound
    (shape : 2*(a*(a+1))+b*b+c*c+d*d ≤ 4*p+1) :
    (a+b+c+d)*(a+b+c+d+1) ≤ 14*p+2 := by
  let m := a+b+c+d
  have e : m*(m+1)%14 ≤ 2 ∨ 6 ≤ m*(m+1)%14 := by
    have hv := Nat.mod_lt m (by decide : 0 < 14)
    rw [Nat.mul_mod,Nat.add_mod m]
    interval_cases m%14 <;> decide
  have upper : m*(m+1) ≤ 14*p+5 := by
    unfold m
    zify at shape ⊢
    nlinarith only [shape,sq_nonneg ((b : ℤ)-2*a-1),sq_nonneg ((c : ℤ)-2*a-1),
      sq_nonneg ((d : ℤ)-2*a-1),sq_nonneg ((b : ℤ)-c),sq_nonneg ((b : ℤ)-d),
      sq_nonneg ((c : ℤ)-d)]
  change m*(m+1) ≤ _
  omega

theorem two_sum_bound (hp : 11 ≤ p) (shape : 2*(a*(a+1))+b*b+c*c ≤ 4*p+9) :
    (a+b+c)*(a+b+c+1) ≤ 14*p+2 := by
  zify at hp shape ⊢
  nlinarith only [hp,shape,sq_nonneg ((b : ℤ)-2*a-1),sq_nonneg ((c : ℤ)-2*a-1),
    sq_nonneg ((b : ℤ)-c)]

theorem one_sum_bound (hp : 11 ≤ p) (shape : 2*(a*(a+1))+b*b ≤ 4*p+45)
    {m : ℕ} (le : m ≤ a+b+1) : m*(m+1) ≤ 14*p+2 := by
  have bound : 2*((a+b)*(a+b+1)) ≤ 12*p+136 := by
    zify at shape ⊢
    nlinarith only [shape,sq_nonneg (2*(a : ℤ)-b+1)]
  by_cases h : m ≤ 12
  · nlinarith
  zify at bound h le ⊢
  have lo : (13 : ℤ) ≤ m := by omega
  have e : ((m : ℤ)-1)*m ≤ (a+b)*(a+b+1 : ℤ) :=
    mul_le_mul (by omega) le (by omega) (by omega)
  nlinarith only [bound,e,lo,sq_nonneg ((m : ℤ)-13)]

#print axioms one_of_seven
#print axioms three_sum_bound
#print axioms two_sum_bound
#print axioms one_sum_bound

end Arxiv.«2612.03591».Fibres
