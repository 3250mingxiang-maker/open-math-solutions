/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ProjectedRow

/-!
# Rounding at a prime quotient of order five
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {a b c i j p r s : ℕ}

def AtFive (a b c i j p : ℕ) : Prop :=
  ∀ r ≤ b, ∀ s ≤ c, (r+2*s)%5 = (i+2*j)%5 →
    a*(a+1)/2 + (r*(b-r)+s*(c-s)) + (if r=i ∧ s=j then 1 else 2) ≤ p

theorem no_fifth (hp : 7 ≤ p) (prime : p.Prime) : ¬ 5 ∣ 2*p := by
  intro dv
  have five : Nat.Prime 5 := by decide
  have h := (five.dvd_mul.mp dv).resolve_left (by decide)
  have e : 5 = p := (Nat.prime_dvd_prime_iff_eq five prime).mp h
  omega

theorem round_fifth {m : ℕ} (hp : 7 ≤ p) (prime : p.Prime)
    (bound : m*(m+1) ≤ 10*p+6) : m*(m+1) ≤ 10*p+2 := by
  have split : m*(m+1)%10 ≤ 2 ∨ m*(m+1)%10 = 6 ∧ m%5 = 2 := by
    have hv := Nat.mod_lt m (by decide : 0 < 10)
    rw [Nat.mul_mod,Nat.add_mod m]
    have h : m%5 = m%10%5 := by omega
    rw [h]
    interval_cases m%10 <;> decide
  by_contra! fail
  have e : m*(m+1) = 10*p+6 := by omega
  obtain ⟨s,hs⟩ : ∃ s, m = 5*s+2 := ⟨m/5,by omega⟩
  apply no_fifth hp prime
  refine ⟨s*(s+1),?_⟩
  rw [hs] at e
  nlinarith

theorem five_squares (shape : 2*(a*(a+1)) + b*b + c*c ≤ 4*p+2) :
    (a+b+c)*(a+b+c+1) ≤ 10*p+6 := by
  zify at shape ⊢
  nlinarith only [shape,sq_nonneg ((b : ℤ)-2*a-1),sq_nonneg ((c : ℤ)-2*a-1),
    sq_nonneg ((b : ℤ)-c)]

theorem absent_row (hp : 7 ≤ p) (shape : 2*(a*(a+1)) + b*b ≤ 4*p+21) :
    (a+b)*(a+b+1) ≤ 10*p+2 := by
  have le : 2*((a+b)*(a+b+1)) ≤ 12*p+64 := by
    zify at shape ⊢
    nlinarith only [shape,sq_nonneg (2*(a : ℤ)-b+1)]
  by_cases h : p = 7
  · have : a+b ≤ 8 := by nlinarith
    nlinarith
  · omega

#print axioms no_fifth
#print axioms round_fifth
#print axioms five_squares
#print axioms absent_row

end Arxiv.«2612.03591».Fibres
