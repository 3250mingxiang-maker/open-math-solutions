/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Tariff

/-!
# A closed estimate for the deletion recurrence from size 160 onwards
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fifth

open Finset Support Moment Growth

variable {m i j c u d : ℕ}

theorem exponential_eight (hi : 8 ≤ i) : 20*(i+1) ≤ 2^(i+1) := by
  induction i,hi using Nat.le_induction with
  | base => decide
  | succ i h ih =>
    rw [pow_succ _ (i+1)]
    omega

theorem ramp_length (hj : 12 ≤ j) : 25*(j+1)*2^j ≤ 4*3^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [pow_succ 2,pow_succ 3]
    linarith only [ih,Nat.mul_le_mul_right (2^j) (show 2*(j+1+1) ≤ 3*(j+1) by omega)]

def Ramp (m j c u : ℕ) : Prop :=
  c-m/40 ≤ u+2 ∨ j < 2*m/25 ∧ 2*3^j ≤ (u+2)*2^j

def Reserve (m c u : ℕ) : Prop :=
  4*m*m ≤ 20*u+5*(c-m/40)*(c-m/40)

theorem ramp_start (hm : 160 ≤ m) : Ramp m 0 m 0 :=
  Or.inr ⟨by omega,by decide⟩

theorem reserve_ready (eq : j+c = m) (early : j ≤ 2*m/25) : Reserve m c u := by
  have h : 179*m ≤ 200*(c-m/40) := by omega
  unfold Reserve
  nlinarith [Nat.mul_le_mul h h]

theorem ramp_step (hm : 160 ≤ m) (eq : j+c = m) (hr : Ramp m j c u)
    (hd : min (u+2) (c-m/40) ≤ 2*d) :
    Ramp m (j+1) (c-1) (u+d) := by
  by_cases done : c-m/40 ≤ u+2
  · exact Or.inl (by omega)
  have h := hr.resolve_left done
  have step : 2*3^(j+1) ≤ (u+d+2)*2^(j+1) := by
    rw [pow_succ,pow_succ 2]
    have rate : 3*(u+2) ≤ 2*(u+d+2) := by omega
    nlinarith [Nat.mul_le_mul_right (2^j) rate,h.2]
  by_cases early : j+1 < 2*m/25
  · exact Or.inr ⟨early,step⟩
  have test := ramp_length (show 12 ≤ j+1 by omega)
  have large : 25*(j+1+1) ≤ 2*(u+d+2) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^(j+1) by positivity)
    nlinarith only [test,step]
  exact Or.inl (by omega)

theorem reserve_step (eq : j+c = m) (hr : Ramp m j c u)
    (hd : min (u+2) (c-m/40) ≤ 2*d) (pot : Reserve m c u) (hc : 2 ≤ c) :
    Reserve m (c-1) (u+d) := by
  rcases hr with h|h
  · unfold Reserve at *
    rw [min_eq_right h] at hd
    by_cases lo : c ≤ m/40
    · rw [Nat.sub_eq_zero_of_le lo] at pot
      omega
    have e : c-m/40 = c-1-m/40+1 := by omega
    rw [e] at pot hd
    nlinarith
  exact reserve_ready (j := j+1) (by omega) (by omega)

#print axioms exponential_eight
#print axioms ramp_length
#print axioms ramp_start
#print axioms reserve_ready
#print axioms ramp_step
#print axioms reserve_step

end Arxiv.«2612.03591».Fifth
