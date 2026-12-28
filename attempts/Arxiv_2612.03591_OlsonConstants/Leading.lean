/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Uniform
public import Formula

/-!
# Effective asymptotic bounds for both statements

These estimates use only the unconditional deletion analysis. The statement
about Olson constants includes the extra one from the least forcing size.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Finset Growth Support

def fourthRoot (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

theorem root_iff {n k : ℕ} : k ≤ fourthRoot n ↔ k^4 ≤ n := by
  unfold fourthRoot
  rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]

theorem size_scale {n m : ℕ} (h : m*m+2 ≤ 16*n) :
    m ≤ 2*(fourthRoot n+1) * (2*(fourthRoot n+1)) := by
  let s := fourthRoot n+1
  have lt : n < s^4 := lt_of_not_ge (fun he => (Nat.not_succ_le_self _) (root_iff.mpr he))
  change m ≤ 2*s*(2*s)
  by_contra! bad
  nlinarith [Nat.mul_le_mul bad.le bad.le]

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem free_leading {A : Finset G} (hf : IsZeroSumFree A) :
    A.card ≤ Nat.sqrt (2*Fintype.card G) + 28*(fourthRoot (Fintype.card G)+1) := by
  classical
  have hM := card_le_univ (sums A id)
  have hm := size_scale ((rough_support hf).trans (Nat.mul_le_mul_left 16 hM))
  have hs := uniform_support hf (by omega) hm
  have h := Nat.le_sqrt'.mpr (hs.trans (Nat.mul_le_mul_left 2 hM))
  omega

theorem olson_leading (G : Type*) [AddCommGroup G] [Fintype G] :
    olsonConstant G ≤ Nat.sqrt (2*Fintype.card G) + 28*(fourthRoot (Fintype.card G)+1)+1 :=
  Nat.sInf_le fun _ he hf => by have := free_leading hf; omega

theorem leading_slack {n t : ℕ} (large : (30*t+1)^4 ≤ n) :
    t*(28*(fourthRoot n+1)+2) < Nat.sqrt n := by
  have hr := root_iff.mpr large
  have hu : fourthRoot n * fourthRoot n ≤ Nat.sqrt n := Nat.sqrt_le _
  nlinarith [Nat.mul_le_mul_right (fourthRoot n+1) hr]

theorem compare_floor {n : ℕ} (hn : 6 ≤ n) :
    Nat.sqrt n ≤ squareCut n ∧ Nat.sqrt (2*n) ≤ squareCut n+1 ∧
      squareCut n ≤ olsonConstant (ZMod n) := by
  have h₁ : Nat.sqrt n ≤ squareCut n := Nat.sqrt_le_sqrt (by omega)
  have h₂ := Nat.sqrt_succ_le_succ_sqrt (2*n-1)
  rw [show (2*n-1).succ=2*n by omega] at h₂
  have h := candidate_lower (n := n) (by omega)
  simp only [candidate,ite_eq_right (by omega : ¬ n ≤ 5)] at h
  exact ⟨h₁,h₂,by split at h <;> omega⟩

theorem both_leading (G : Type*) [AddCommGroup G] [Fintype G] {t : ℕ}
    (ht : 0 < t) (large : (30*t+1)^4 ≤ Fintype.card G) :
    t*olsonConstant G < (t+1)*Nat.sqrt (2*Fintype.card G) ∧
    t*olsonConstant G < (t+1)*olsonConstant (ZMod (Fintype.card G)) := by
  have low := (Nat.pow_le_pow_left (show 2 ≤ 30*t+1 by omega) 4).trans large
  have h := leading_slack large
  have le := Nat.mul_le_mul_left t (olson_leading G)
  obtain ⟨h₁,h₂,h₃⟩ := compare_floor (n := Fintype.card G) (by omega)
  have h₄ := Nat.sqrt_le_sqrt (by omega : Fintype.card G ≤ 2*Fintype.card G)
  constructor
  · nlinarith
  · nlinarith [Nat.mul_le_mul_left t h₂,Nat.mul_le_mul_left t h₃]

#print axioms root_iff
#print axioms size_scale
#print axioms free_leading
#print axioms olson_leading
#print axioms leading_slack
#print axioms compare_floor
#print axioms both_leading

end Arxiv.«2612.03591».Bounds
