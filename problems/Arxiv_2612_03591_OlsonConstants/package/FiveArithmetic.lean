/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import NearFive
public import FifthInequality

/-!
# The triangular inequality including the possibility of an empty row
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {a b c i j p r s : ℕ}

theorem one_of_five (hi : i ≤ b) :
    ∃ r ≤ b, r%5 = i%5 ∧ b*b ≤ 4*(r*(b-r))+25 := by
  obtain ⟨r,hr,hmod,ha,hb⟩ : ∃ r ≤ b, r%5 = i%5 ∧ 2*r ≤ b+5 ∧ b ≤ 2*r+5 := by
    by_cases h : 2*i ≤ b
    · refine ⟨i+5*((b-2*i+5)/10),?_,?_,?_,?_⟩ <;> omega
    · refine ⟨i-5*((2*i-b+5)/10),?_,?_,?_,?_⟩ <;> omega
  refine ⟨r,hr,hmod,?_⟩
  zify [hr] at ha hb ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem five_triangle (hp : 7 ≤ p) (prime : p.Prime)
    (hi : i ≤ b) (hj : j ≤ c) (price : AtFive a b c i j p) :
    (a+b+c)*(a+b+c+1) ≤ 10*p+2 := by
  obtain ⟨k,hk⟩ := Nat.even_mul_succ_self a
  by_cases hb : b = 0
  · subst b
    obtain ⟨s,hs,modulus,cost⟩ := one_of_five hj
    have hc := price 0 le_rfl s hs (by omega)
    rw [zero_mul,zero_add] at hc
    rw [add_zero]
    apply absent_row hp
    split at hc <;> omega
  by_cases hc : c = 0
  · subst c
    obtain ⟨r,hr,modulus,cost⟩ := one_of_five hi
    have hb' := price r hr 0 le_rfl (by omega)
    rw [zero_mul,add_zero] at hb'
    rw [add_zero]
    apply absent_row hp
    split at hb' <;> omega
  obtain ⟨r,hr,s,hs,modulus,cost⟩ := near_five (by omega) (by omega) hi hj
  have le := price r hr s hs modulus
  apply round_fifth hp prime
  apply five_squares
  split at le <;> rename_i eq
  · rw [ite_eq_left eq] at cost
    omega
  · rw [ite_eq_right eq] at cost
    omega

#print axioms one_of_five
#print axioms five_triangle

end Arxiv.«2612.03591».Fibres
