/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Distinguished

/-!
# Passing to a signed set and a distinguished subset
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

theorem reorient (hf : IsZeroSumFree A) (sub : R ⊆ A) :
    let w := signed R (id : G → G)
    (A.image w).card = A.card ∧ R.image w ⊆ A.image w ∧ Sole (A.image w) (R.image w) := by
  let w := signed R (id : G → G)
  have inj : Set.InjOn w (A : Set G) := Projection.orientation_injective hf R
  have parts : R.image w ⊆ A.image w := image_mono _ sub
  have uniq : ∀ S ⊆ A, (∑ i ∈ S, w i) = ∑ i ∈ R, w i → S = R := by
    apply (signing_iff sub w).mp
    have neg : signed R w = id := by
      funext i
      by_cases hi : i ∈ R <;> simp [w,signed,hi]
    rw [neg]
    exact hf
  refine ⟨card_image_of_injOn inj,parts,?_⟩
  intro T ht eq
  obtain ⟨S,hs,rfl⟩ := subset_image_iff.mp ht
  rw [inter_eq_right.mpr parts] at eq ⊢
  rw [sum_image (inj.mono hs),sum_image (inj.mono sub)] at eq
  rw [uniq _ hs eq]

#print axioms reorient

end Arxiv.«2612.03591».Fibres
