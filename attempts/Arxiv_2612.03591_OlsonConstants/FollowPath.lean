/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PriceStep

/-!
# Checking a whole deletion path by induction on its list of choices
-/

@[expose] public section

namespace Arxiv.«2612.03591».Schedules

open Finset Support Moment Growth Threshold Tariffs Rates

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {C A : Finset G} {m c s v i k b n u d j B N : ℕ} {f : Book} {Y : ℕ → ℕ}


def sideAt (c u lo : ℕ) : ℕ := min (u+2) (max c (lo-2))

def path (f : Book) (Y : ℕ → ℕ) (m i B N : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | c,u,_s,[] => decide (B < u+floorAt Y m i c)
  | c,u,s,j::js =>
    let lo := floorAt Y m i c
    let b := sideAt c u lo
    decide (i+2 ≤ c ∧ B < u+2*Y (c-1)) &&
    allowed f c i b (max N (u+lo)) s j &&
    path f Y m i B N (c-1) (u+cost f c i b j) (nextRoom s c (B-u)) js

variable {js : List ℕ}

set_option maxHeartbeats 2000000

theorem follow_path (prefixProof : Prefix 63) (valid : ValidBook f)
    (ha : IsZeroSumFree A) (hm : A.card = m) (hi : m < 147)
    (prior : PriorAt i m Y) (order : N ≤ Fintype.card G)
    (way : Room s C A) (block : Unfinished s A)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (iv : (involutions C).card = i)
    (rem : u+(sums C id).card ≤ B) (sum : u+(sums C id).card ≤ Fintype.card G)
    (test : path f Y m i B N C.card u s js = true) : False := by
  induction js generalizing C u s with
  | nil =>
    have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.sub)
    have le := card_le_card way.sub
    have := lower_support prior (by omega) hi hf iv
    rw [path,decide_eq_true_eq] at test
    omega
  | cons j js ih =>
    let lo := floorAt Y m i C.card
    let b := sideAt C.card u lo
    rw [path] at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨room,half⟩,pay⟩,rest⟩ := test
    have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.sub)
    have le := card_le_card way.sub
    have small : lo ≤ (sums C id).card := lower_support prior (by omega) hi hf iv
    have big := Fifth.pair_linear hf (by omega)
    have pos : 0 < b := by unfold b sideAt; omega
    have left : b+2 ≤ (sums C id).card := by unfold b sideAt; omega
    have right : b+(sums C id).card ≤ Fintype.card G+2 := by unfold b sideAt; omega
    obtain ⟨x,mem,keep,charge⟩ := priced_deletion prefixProof valid ha way block gen iv
      room (by omega) pay (max_le order (show u+lo ≤ _ by omega)) pos left right
    have cnt := card_erase_of_mem mem
    have generates : AddSubgroup.closure (C.erase x : Set G) = ⊤ := by
      by_contra fail
      have shrink := proper_halving mem gen fail
      have smallFree : IsZeroSumFree (C.erase x) :=
        fun _ h => hf _ (h.trans (erase_subset _ _))
      have l := prior G (C.erase x) (by omega) smallFree keep
      rw [cnt] at l
      omega
    have next := room_erase mem way (show (sums C id).card ≤ B-u by omega)
    refine ih next (unfinished_mono block (min_le_left _ _)) generates keep
      (u := u+cost f C.card i b j) ?_ ?_ ?_
    · exact (add_assoc _ _ _).le.trans
        ((Nat.add_le_add_left charge _).trans rem)
    · exact (add_assoc _ _ _).le.trans
        ((Nat.add_le_add_left charge _).trans sum)
    rw [cnt]
    exact rest

#print axioms follow_path

end Arxiv.«2612.03591».Schedules
