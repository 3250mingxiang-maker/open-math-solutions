/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Upgrade

/-!
# Using the parity of the kernel in the endpoint budget
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A : Finset G} {q : ℕ} [NeZero q] {p : G →+ ZMod q} {f : G → G × ℤ}
  {m M h a b r j : ℕ} {B W P : ℤ}

def loadCost (m h a : ℕ) (B : ℤ) : ℤ :=
  (4*B-2)*h+(a : ℤ)*(h-a)+2-((h : ℤ)-2*a-((h%2 : ℕ) : ℤ))*m

def loadSlack (m h a : ℕ) (B : ℤ) : ℕ :=
  (loadCost m h a B).toNat/(2*h)

def ParityUpper (m h : ℕ) (W B : ℤ) : Prop :=
  2*(h : ℤ)*W ≤ (m : ℤ)^2 + ((h%2 : ℕ) : ℤ)*m + (4*B-2)*h+2

theorem parity_upper (onto : Function.Surjective p) (ha : IsZeroSumFree A)
    (crit : Critical A) (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (cover : Covers p A f B (weight A f-B)) :
    ParityUpper A.card (Nat.card p.ker) (weight A f) B := by
  let h := Nat.card p.ker
  change ParityUpper _ h _ _
  unfold ParityUpper
  by_cases odd : h%2 = 1
  · obtain ⟨d,le,_,high⟩ := upper_of_covered onto ha crit align cap cover
    change 2*(h : ℤ)*_ ≤ _ + _ + _*h + 2 at high
    rw [odd]
    have hmul := mul_le_mul_of_nonneg_right (show (d : ℤ) ≤ 1 by omega)
      (Int.natCast_nonneg A.card)
    push_cast
    linarith only [high,hmul]
  have low : (sums A id).card ≤ A.card*A.card/2+1 := by
    rcases crit with h|⟨par,_⟩
    · exact h
    rw [Lift.quotient_size p onto] at par
    obtain ⟨k,hk⟩ := (Nat.odd_mul.mp par).1
    unfold h at odd
    omega
  obtain ⟨R,hr,eq⟩ := align.2.2.2
  obtain ⟨x,unique⟩ := unique_signs ha hr
  rw [← eq] at unique
  have step := cover.cost onto (cover.unique_gap unique).le
  rw [eq,signed_card hr] at step
  have hh : 2*(sums A id).card ≤ A.card*A.card+2 := by omega
  have hu : 2*(weight A f-B-B+1).toNat * h ≤ A.card*A.card+2 := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ step).trans hh
  have bound : 2*((weight A f-B-B+1).toNat : ℤ)*h ≤ (A.card : ℤ)*A.card+2 := by
    exact_mod_cast hu
  have hlo : weight A f-2*B+1 ≤ ((weight A f-B-B+1).toNat : ℤ) := by omega
  rw [show h%2 = 0 by omega]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg h)]

theorem load_bound (le : m ≤ M) (less : b ≤ a) (half : 2*a ≤ h) (pos : 0 < h)
    (high : ParityUpper M h W B) (cheap : Cheap M h b P) (eq : W = P+j) :
    2*(h : ℤ)*j+2*((a : ℤ)-b)*m ≤ loadCost m h a B ∧ j ≤ loadSlack m h a B := by
  have lo : (b : ℤ) ≤ a := by omega
  have fit : (a : ℤ)+b ≤ h := by omega
  have nn : (0 : ℤ) ≤ h-2*(b : ℤ)-((h%2 : ℕ) : ℤ) := by omega
  have bud : 2*(h : ℤ)*j+2*((a : ℤ)-b)*m ≤ loadCost m h a B := by
    unfold Cheap at cheap
    unfold ParityUpper at high
    unfold loadCost
    nlinarith only [high,cheap,congrArg (fun x => (h : ℤ)*x) eq,
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr fit),
      mul_le_mul_of_nonneg_left (show (m : ℤ) ≤ M by omega) nn]
  refine ⟨bud,?_⟩
  rw [loadSlack,Nat.le_div_iff_mul_le (by omega),mul_comm]
  have : 2*(h : ℤ)*j ≤ ((loadCost m h a B).toNat : ℤ) := by
    have : 0 ≤ 2*((a : ℤ)-b)*m := by
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr lo)) (Int.natCast_nonneg m)
    omega
  exact_mod_cast this

#print axioms parity_upper
#print axioms load_bound

end Arxiv.«2612.03591».Threshold
