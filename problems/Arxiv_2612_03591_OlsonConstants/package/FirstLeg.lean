/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Coarse
public import Opening
public import Itinerary

/-!
# Preserving generation and tracking individual losses in the first 39 deletions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Arxiv.«2612.03591».Bracket

theorem first_margin {m k : ℕ} (hm : 500 ≤ m) (hk : m-39 ≤ k) :
    5*m*(m+1) < 6*k*k := by
  have h : m ≤ k+39 := by omega
  nlinarith [Nat.mul_le_mul h h,Nat.mul_le_mul_right k (show 461 ≤ k by omega)]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A C : Finset G} {m j u t : ℕ}

structure March (A C : Finset G) : Prop where
  route : Route C A
  gen : AddSubgroup.closure (C : Set G) = ⊤
  large : 200 ≤ C.card
  space : 24*C.card+(sums C id).card ≤ Fintype.card G
  spent : 80*(sums C id).card+80*11500 ≤ 47*C.card*(C.card+1)

theorem retain {x : G} (hf : IsZeroSumFree C)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (hx : x ∈ C)
    (hc : 201 ≤ C.card)
    (safe : 5*(sums C id).card < 3*(C.card-1)*(C.card-1)) :
    AddSubgroup.closure (C.erase x : Set G) = ⊤ := by
  by_contra bad
  have he := card_erase_of_mem hx
  have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
  have lower := three_tenths hf' (by omega)
  rw [he] at lower
  rw [proper_halving hx gen bad] at safe
  omega

set_option maxHeartbeats 1600000

theorem leg (hm : 500 ≤ m) (limit : 2*t ≤ m*(m+1)) (room : t ≤ Fintype.card G)
    (ha : IsZeroSumFree A) (hi : (involutions A).card ≤ 8)
    (way : Route C A) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (size : C.card = m-39+j) (rem : u+(sums C id).card ≤ t)
    (checks : Ready m (spent j C.card u)) :
    ∃ B, March A B := by
  induction j generalizing C u with
  | zero =>
    rw [spent] at checks
    obtain ⟨h₁,h₂⟩ := checks
    rw [add_zero] at size
    refine ⟨C,way,gen,by omega,by omega,?_⟩
    rw [size]
    rw [mul_assoc 40] at h₂
    omega
  | succ j ih =>
    have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.1)
    have hs : involutions C ⊆ involutions A := filter_subset_filter _ way.1
    obtain ⟨x,hx,loss⟩ := pay hf (by omega) gen ((card_le_card hs).trans hi) (rem.trans room)
    have h := first_margin hm (show m-39 ≤ C.card-1 by omega)
    have safe : 5*(sums C id).card < 3*(C.card-1)*(C.card-1) := by nlinarith
    have keep := retain hf gen hx (by omega) safe
    have upper : 5*(sums C id).card ≤ 3*C.card*(C.card+1) := by
      have := Nat.sub_add_cancel (show 1 ≤ C.card by omega)
      nlinarith
    have he := card_erase_of_mem hx
    rw [spent] at checks
    exact ih (route_erase hx way upper) keep (by omega) (u := u+cost C.card u)
      (by omega) (by rwa [he])

omit [Fintype G] in
theorem eight_at_start (hm : 500 ≤ A.card) (hi : A.card < 1000)
    (limit : 2*(sums A id).card ≤ A.card*(A.card+1))
    (ha : IsZeroSumFree A) : (involutions A).card ≤ 8 := by
  refine eight (lo := A.card) (t := (sums A id).card+1)
    (card_le_card (filter_subset _ _)) ?_ (Nat.lt_succ_of_le (involution_budget ha))
  have := Nat.sub_add_cancel (show 8 ≤ A.card by omega)
  nlinarith [Nat.mul_le_mul_right A.card (show A.card ≤ 999 by omega)]

theorem begin_march (hm : 500 ≤ A.card) (hi : A.card < 1000)
    (limit : 2*(sums A id).card ≤ A.card*(A.card+1))
    (ha : IsZeroSumFree A) (gen : AddSubgroup.closure (A : Set G) = ⊤) :
    ∃ B, March A B := by
  have inv := eight_at_start hm hi limit ha
  exact leg hm limit (card_le_univ _) ha inv (route_self A) gen (by omega)
    (by omega) (starts hm hi)

#print axioms first_margin
#print axioms retain
#print axioms leg
#print axioms eight_at_start
#print axioms begin_march

end Arxiv.«2612.03591».Threshold
