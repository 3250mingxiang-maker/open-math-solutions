/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import StopPoint

/-!
# The exact numerical hypotheses for the large Fourier argument
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A C : Finset G} {m t : ℕ}

/-- Data on the group and the remaining free set. It does not mention the
    original set, its support, or the induction hypothesis. -/
structure Window (m : ℕ) (C Z : Finset G) : Prop where
  large : 1000 ≤ m
  lower : m ≤ 2*C.card
  upper : 20*C.card ≤ 19*m
  order : m*m ≤ 5*Fintype.card G
  gen : AddSubgroup.closure (C : Set G) = ⊤
  free : IsZeroSumFree C
  thick : 23*m*m ≤ 1000*Z.card
  side : 2*Z.card ≤ Fintype.card G
  moves : ∀ x ∈ directions C, 40*boundary Z x ≤ 47*C.card
  wide : 19*C.card ≤ 10*(directions C).card
  balls : ∀ j : ℕ, min (5*Fintype.card G) (7*C.card*(j+1)) ≤
    5*((j+1) • directions C).card

omit [Fintype G] in
theorem order_estimate (prior : Prior G m t) (he : A.card = m)
    (ha : IsZeroSumFree A) : m*m ≤ 5*(sums A id).card := by
  rw [← he]
  exact prior.basic _ ha

theorem choose_side (hm : 1000 ≤ m) (prior : Prior G m t) (hf : IsZeroSumFree C)
    (low : m ≤ 2*C.card)
    (rem : 23*m*m+1000*(sums C id).card ≤ 1000*Fintype.card G)
    (quiet : Quiet C) :
    ∃ Z : Finset G, 23*m*m ≤ 1000*Z.card ∧ 2*Z.card ≤ Fintype.card G ∧
      ∀ x ∈ directions C, 40*boundary Z x ≤ 47*C.card := by
  let b := (23*m*m+999)/1000
  have hc := core_card (show FreeWeights C id from hf) (card_pos.mp (by omega))
  have hu := prior.basic C hf
  have hl : b ≤ (core C id).card := by
    have lo : 23*m*m+999+2000 ≤ 1000*(sums C id).card := by
      nlinarith [Nat.mul_le_mul low low,Nat.mul_le_mul hm hm]
    unfold b
    omega
  have hr : b+(core C id).card ≤ Fintype.card G := by unfold b; omega
  obtain ⟨Z,hZ,side,moves⟩ := smaller_side _ _ hl hr
  refine ⟨Z,by unfold b at hZ; omega,side,fun x hx => ?_⟩
  rw [moves]
  exact quiet _ hx

theorem sharp_balls (hm : 1000 ≤ m) (prior : Prior G m t) (hf : IsZeroSumFree C)
    (low : m ≤ 2*C.card) (high : 20*C.card ≤ 19*m)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (bound : 2*(sums C id).card ≤ m*(m+1)) :
    19*C.card ≤ 10*(directions C).card ∧
      ∀ j : ℕ, min (5*Fintype.card G) (7*C.card*(j+1)) ≤
        5*((j+1) • directions C).card := by
  let x := width C (m/50)
  let v := Growth.slope x (m/10)
  have hi := few_involutions hm hf bound
  have hw := width_bound hf hi
  have hx : 19*C.card ≤ 10*x := by unfold x width; omega
  have hv : 7*C.card ≤ 5*v := by unfold v Growth.slope x width; omega
  refine ⟨by unfold x at hx; omega, fun j => ?_⟩
  have h := signed_balls hf gen hi (tenth_capacity hm prior hf (by omega)) j
  have hu := Nat.mul_le_mul_left 5 h
  change 5*min (Fintype.card G) (x+j*v) ≤ _ at hu
  have hstep : 7*C.card*(j+1) ≤ 5*(x+j*v) := by
    nlinarith [Nat.mul_le_mul_left j hv]
  omega

theorem find_window (hm : 1000 ≤ m) (prior : Prior G m (sums A id).card)
    (he : A.card = m) (ha : IsZeroSumFree A)
    (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (bound : 2*(sums A id).card ≤ m*(m+1)) :
    ∃ C ⊆ A, 3*m < 4*C.card ∧ ∃ Z : Finset G, Window m C Z := by
  have room := card_le_univ (sums A id)
  obtain ⟨B,hb,top,above,hgen,loss⟩ := first_stop hm prior ha gen bound room
    (show 0+A.card=m by omega) (by omega) (w := 0) (by omega) (launch_zero hm)
  have hf : IsZeroSumFree B := fun _ h => ha _ (h.trans hb)
  obtain ⟨C,hc,hi,lo,hg,hrem,q⟩ := second_stop hm prior hf hgen (by omega) top loss
    (ample_start hm above loss)
  have hfc : IsZeroSumFree C := fun _ h => hf _ (h.trans hc)
  obtain ⟨Z,thick,side,moves⟩ := choose_side hm prior hfc (by omega) (by omega) q
  obtain ⟨wide,balls⟩ := sharp_balls hm prior hfc (by omega) hi hg (by omega)
  have := order_estimate prior he ha
  exact ⟨C,hc.trans hb,lo,Z,hm,by omega,hi,by omega,hg,hfc,thick,side,moves,wide,balls⟩

#print axioms order_estimate
#print axioms choose_side
#print axioms sharp_balls
#print axioms find_window

end Arxiv.«2612.03591».Threshold
