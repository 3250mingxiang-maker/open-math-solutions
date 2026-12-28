/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Shape
public import SecondLeg

/-!
# Extracting a thick side and large balls at a shorter stop
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open scoped Pointwise
open Arxiv.«2612.03591».Bracket

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A C : Finset G}

theorem range_balls (hf : IsZeroSumFree C) (hc : 200 ≤ C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (hi : (involutions C).card ≤ 8) :
    19*C.card ≤ 10*(directions C).card ∧
      ∀ j : ℕ, min (5*Fintype.card G) (7*C.card*(j+1)) ≤
        5*((j+1) • directions C).card := by
  let x := Growth.width C 8
  let v := Growth.slope x (slots C.card)
  have hw := width_bound hf hi
  have hx : 19*C.card ≤ 10*x := by unfold x Growth.width; omega
  have hv : 7*C.card ≤ 5*v := by unfold v Growth.slope x Growth.width slots; omega
  refine ⟨by unfold x at hx; omega, fun j => ?_⟩
  have h := signed_balls hf gen hi (bounded_slots hf) j
  have hu := Nat.mul_le_mul_left 5 h
  change 5*min (Fintype.card G) (x+j*v) ≤ _ at hu
  have hstep : 7*C.card*(j+1) ≤ 5*(x+j*v) := by
    nlinarith [Nat.mul_le_mul_left j hv]
  omega

theorem quiet_side (ha : IsZeroSumFree A) (inv : (involutions A).card ≤ 8)
    (march : March A C) (quiet : Quiet C) :
    ∃ Z : Finset G, Shape C Z ∧ 24*C.card ≤ Z.card ∧
      ∀ x ∈ directions C, 40*boundary Z x ≤ 47*C.card := by
  obtain ⟨way,gen,lo,space,_⟩ := march
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.1)
  have hs : involutions C ⊆ involutions A := filter_subset_filter _ way.1
  have hc := core_card (show FreeWeights C id from hf) (card_pos.mp (by omega))
  have lower := three_tenths hf lo
  have hl : 24*C.card ≤ (core C id).card := by
    have : 24*C.card+2 ≤ (sums C id).card := by nlinarith
    omega
  have hr : 24*C.card+(core C id).card ≤ Fintype.card G := by omega
  obtain ⟨Z,thick,side,moves⟩ := smaller_side _ _ hl hr
  obtain ⟨wide,balls⟩ := range_balls hf lo gen ((card_le_card hs).trans inv)
  refine ⟨Z,⟨by omega,card_pos.mp (by omega),side,gen,wide,balls⟩,thick,fun x hx => ?_⟩
  rw [moves]
  exact quiet _ hx

#print axioms range_balls
#print axioms quiet_side

end Arxiv.«2612.03591».Threshold
