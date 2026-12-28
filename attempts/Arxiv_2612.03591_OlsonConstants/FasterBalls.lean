/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitRate
public import Baseline
public import QuietSide

/-!
# A uniform lower bound on the sizes of balls from set size 80
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open scoped Pointwise
open Arxiv.«2612.03591».Bracket

variable {k c : ℕ}

def seats (c : ℕ) : ℕ := (5*(c-1)+400)/40

theorem seats_bound (le : k*k ≤ 5*(c-1)) : k ≤ seats c := by
  have h : 40*k ≤ k*k+400 := by
    zify
    nlinarith [sq_nonneg ((k : ℤ)-20)]
  unfold seats
  omega

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem bounded_seats (hf : IsZeroSumFree C) (H : Finset G) (hz : 0 ∈ H)
    (hs : Subclosed H) (lt : H.card < C.card) :
    (C ∩ H).card ≤ seats C.card := by
  let L := subgroup H hz hs
  have sub : ((C ∩ H : Finset G) : Set G) ⊆ L := fun _ hx => (mem_inter.mp hx).2
  have small : sums (C ∩ H) id ⊆ H := fun _ h => sum_in_group L sub h
  have lo := Fifth.support_fifth (C := C ∩ H) (fun _ h => hf _ (h.trans inter_subset_left))
  have t := card_le_card small
  exact seats_bound (by omega)

theorem branch_balls (hf : IsZeroSumFree C) (hc : 80 ≤ C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (hi : (involutions C).card ≤ 8) :
    19*C.card ≤ 10*(directions C).card ∧
      ∀ j : ℕ, min (5*Fintype.card G) (7*C.card*(j+1)) ≤
        5*((j+1) • directions C).card := by
  let x := Growth.width C 8
  let v := Growth.slope x (seats C.card)
  have hw := width_bound hf hi
  have hx : 19*C.card ≤ 10*x := by unfold x Growth.width; omega
  have hv : 7*C.card ≤ 5*v := by unfold v Growth.slope x Growth.width seats; omega
  refine ⟨by unfold x at hx; omega, fun j => ?_⟩
  have h := signed_balls hf gen hi (bounded_seats hf) j
  have hu := Nat.mul_le_mul_left 5 h
  change 5*min (Fintype.card G) (x+j*v) ≤ _ at hu
  have hstep : 7*C.card*(j+1) ≤ 5*(x+j*v) := by
    nlinarith [Nat.mul_le_mul_left j hv]
  omega


variable {b u d H T R : ℕ}

theorem quiet_rate (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (hi : (involutions C).card ≤ 8) (hc : 80 ≤ C.card)
    (lo : T*C.card ≤ b) (pos : 0 < T)
    (left : b+2 ≤ (sums C id).card) (right : b+(sums C id).card ≤ Fintype.card G+2)
    (large : H*C.card ≤ Fintype.card G)
    (fee : ∀ x ∈ directions C, 1000*boundary (core C id) x ≤ R*C.card)
    (test : Lift.Attainable T H R) : Lift.Progression C := by
  have he := core_card (show FreeWeights C id from hf) (card_pos.mp (by omega))
  obtain ⟨Z,thick,side,moves⟩ := smaller_side (core C id) b (by omega) (by omega)
  obtain ⟨wide,balls⟩ := branch_balls hf hc gen hi
  have positive := Nat.mul_pos pos (show 0 < C.card by omega)
  have data : Shape C Z := ⟨by omega,card_pos.mp (by omega),side,gen,wide,balls⟩
  refine test data (lo.trans thick) large ?_
  intro x hx
  rw [moves]
  exact fee _ hx

#print axioms seats_bound
#print axioms bounded_seats
#print axioms branch_balls
#print axioms quiet_rate

end Arxiv.«2612.03591».Threshold
