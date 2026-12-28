/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Fee

/-!
# Subtracting the packing lower bound from the two upper bounds
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : Finset G} {q : ℕ} [NeZero q] {p : G →+ ZMod q}
  {f : G → G × ℤ} {B : ℤ}

def Upper (m h a : ℕ) (W B : ℤ) : Prop :=
  ∃ d : ℕ, d ≤ 1 ∧ 2*a+d ≤ h ∧
    2*(h : ℤ)*W ≤ (m : ℤ)^2 + (d : ℤ)*m + (4*B-2)*h+2

theorem upper_of_covered (onto : Function.Surjective p) (ha : IsZeroSumFree A)
    (crit : Critical A) (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (cover : Covers p A f B (weight A f-B)) :
    Upper A.card (Nat.card p.ker) (zeros A f) (weight A f) B := by
  let h := Nat.card p.ker
  obtain ⟨R,hr,eq⟩ := align.2.2.2
  obtain ⟨x,unique⟩ := unique_signs ha hr
  rw [← eq] at unique
  have gap := cover.unique_gap unique
  rcases crit with low|⟨odd,small⟩
  · refine ⟨0,by decide,by simpa using cap.1,?_⟩
    have step := cover.cost onto gap.le
    rw [eq,signed_card hr] at step
    have hh : 2*(sums A id).card ≤ A.card*A.card+2 := by omega
    have hu : 2*(weight A f-B-B+1).toNat * h ≤ A.card*A.card+2 := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ step).trans hh
    have bound : 2*((weight A f-B-B+1).toNat : ℤ)*h ≤ (A.card : ℤ)*A.card+2 := by
      exact_mod_cast hu
    have hlo : weight A f-2*B+1 ≤ ((weight A f-B-B+1).toNat : ℤ) := by omega
    change 2*(h : ℤ)*weight A f ≤ _ + (4*B-2)*h+2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg h)]
  · have size : Fintype.card G = h*q := Lift.quotient_size p onto
    rw [size] at odd small
    have ho : Odd h := (Nat.odd_mul.mp odd).1
    obtain ⟨j,hj⟩ := ho
    have half : 2*zeros A f ≤ h := cap.1
    refine ⟨1,by decide,by unfold h at *; omega,?_⟩
    have hs : 2*((h : ℤ)*q)+4 ≤ (A.card : ℤ)*(A.card+1) := by exact_mod_cast small
    have up : weight A f ≤ q+2*B-2 := by omega
    change 2*(h : ℤ)*weight A f ≤ _ + (4*B-2)*h+2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left up (Int.natCast_nonneg h)]

variable {m c h a J : ℕ} {W P : ℤ}

theorem subtract_cost (upper : Upper m h a W B) (low : Cheap m h a P)
    (eq : W = P + J) (le : c ≤ m) :
    2*(h : ℤ)*J ≤ Fee h a c B + c + 2 ∧
    (h/2 ≠ a → 2*(h : ℤ)*J + m ≤ (4*B-2)*h + (a : ℤ)*(h-(a : ℤ))+2) := by
  obtain ⟨d,hd,hs,hu⟩ := upper
  have h₁ : 0 ≤ (h : ℤ)-2*a-d := by omega
  have h₂ : (d : ℤ) ≤ 1 := by omega
  unfold Cheap at low
  constructor
  · unfold Fee
    nlinarith [mul_nonneg h₁ (show 0 ≤ (m : ℤ)-c by omega),
      mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg c),
      congrArg (fun x => (h : ℤ)*x) eq]
  · intro miss
    have h₃ : 1 ≤ (h : ℤ)-2*a-d := by omega
    nlinarith [mul_le_mul_of_nonneg_right h₃ (Int.natCast_nonneg m),
      congrArg (fun x => (h : ℤ)*x) eq]

theorem kernel_bound (hc : 720 ≤ c) (le : c ≤ m) (hi : 10*h < 13*c)
    (cap : KernelBounds h a) (size : EndpointSize h c B)
    (upper : Upper m h a W B) (low : Cheap m h a W) : h ≤ 29 := by
  by_contra! lo
  have hu := (subtract_cost (J := 0) upper low (by simp) le).1
  have hneg := excluded_fee hc lo hi cap size
  simp only [Nat.cast_zero, mul_zero] at hu
  omega

#print axioms upper_of_covered
#print axioms subtract_cost
#print axioms kernel_bound

end Arxiv.«2612.03591».Threshold
