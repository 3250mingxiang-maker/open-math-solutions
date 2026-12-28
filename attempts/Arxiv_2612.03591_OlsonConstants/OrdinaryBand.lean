/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CosetCoordinates

/-!
# Restricted sums for an arbitrary chosen number of terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

theorem ordinary_band (hj : Function.Injective j) (h : Lifts j x A)
    (sole : Sole A R) (r : ℕ) (hr : r ≤ A.card) :
    Nonempty (Band j A R (r • x) (r*(A.card-r)) (r = (A ∩ R).card)) := by
  obtain ⟨P,T,ht,eq,et⟩ := h.chart R
  have inj := lift_injective hj x
  have pa : P.card = A.card := by rw [← eq,card_image_of_injective _ inj]
  have tm : T.card = (A ∩ R).card := by rw [← et,card_image_of_injective _ inj]
  rw [← pa] at hr ⊢
  rw [← tm]
  have part {U : Finset (ZMod p)} (hu : U ⊆ P) : U.image (liftMap j x) ⊆ A :=
    (image_mono _ hu).trans eq.subset
  refine ⟨⟨restricted P r,restricted_card P r hr,?_,?_,?_⟩⟩
  · intro marked
    subst r
    apply restricted_marked P T ht
    intro U hu size val
    apply image_injective inj
    rw [et]
    apply sole _ (part hu)
    rw [lift_sum hj,size,val,← et,lift_sum hj]
  · intro marked
    subst r
    refine ⟨_,mem_image.mpr ⟨T,mem_powersetCard.mpr ⟨ht,rfl⟩,rfl⟩,?_⟩
    rw [← et,lift_sum hj]
  · intro z hz
    obtain ⟨U,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨inside,n⟩ := mem_powersetCard.mp mem
    refine ⟨_,part inside,?_,?_⟩
    · rw [lift_sum hj,n]
    · intro e
      have same := image_injective inj (e.trans et.symm)
      rw [← n,same]

#print axioms ordinary_band

end Arxiv.«2612.03591».Fibres
