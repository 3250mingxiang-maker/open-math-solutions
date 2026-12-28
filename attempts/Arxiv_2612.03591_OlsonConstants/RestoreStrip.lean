/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FirstStrip
public import RoomLeft
public import WholeInterval

/-!
# Restore a strip or get a support bound below size ninety-six
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A C : Finset G} {f : G → G × ℤ}
  {h L R m B k s u v W : ℕ}


def Unfinished (s : ℕ) (A : Finset G) : Prop :=
  (96 ≤ A.card → ¬ Estimate A) ∧ (A.card < 96 → s ≤ A.card*A.card-2*(sums A id).card)

theorem unfinished_mono (block : Unfinished s A) (le : v ≤ s) : Unfinished v A :=
  ⟨block.1,fun small => le.trans (block.2 small)⟩

theorem restore_strip (base : 26 ≤ C.card) (way : Room s C A)
    (ha : IsZeroSumFree A) (onto : Function.Surjective p) (align : Oriented A p f)
    (low : 16*C.card < s)
    (fee : Fee (Nat.card p.ker) (zeros A f) C.card B ≤ (16*C.card : ℕ))
    (start : Covers p C f B (weight C f-B)) : Covers p A f B (weight A f-B) := by
  have steps := trail_chain (way.history _ low) align
  have cap := headroom ha align
  obtain ⟨hp,nn,_,R,_,eq⟩ := align
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  exact recover steps onto start hp nn inj rfl le_rfl cap.1 fee
    (fun _ hk _ => back_room base hk)

set_option maxHeartbeats 1400000

theorem exclude_stretch (prefixProof : Prefix 63) (ha : IsZeroSumFree A)
    (way : Room s C A) (block : Unfinished s A)
    (low : 16*C.card < s) (test : usable R C.card = true) (step : Lift.Stretch R C) :
    False := by
  obtain ⟨q,p,L,hq,onto,hl,short,box⟩ := step
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient A p
  obtain ⟨k,B,route,le,fee,ok,start⟩ := first_strip prefixProof way.sub ha onto
    align hl test short (fun i hi => (hf i).trans_le (box i hi))
  have small := prefixed_cap prefixProof ha align
  have cap := headroom ha align
  have bound := (fee_mono small (prefix_half _ _) le B).trans fee
  have cost := bound.trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left 16 le))
  have base : 26 ≤ C.card := by
    simp only [usable,decide_eq_true_eq] at test
    exact test.1
  have final := restore_strip base way ha onto align low cost start
  have part := card_le_card way.sub
  by_cases big : 96 ≤ A.card
  · have crit : Critical A := by
      by_contra fail
      exact block.1 big (outside fail)
    have sat := approved_finish ha crit onto align cap (prefix_half _ _) small
      (max_le big (le.trans part)) ok final
    exact block.1 big (settled onto ha align sat (by omega))
  have finalCost := (fee_mono le_rfl cap.1 part B).trans cost
  have high := oriented_lower ha onto align cap finalCost final
  rw [sq,← Nat.cast_mul] at high
  have := block.2 (by omega)
  omega

#print axioms unfinished_mono
#print axioms restore_strip
#print axioms exclude_stretch

end Arxiv.«2612.03591».Threshold
