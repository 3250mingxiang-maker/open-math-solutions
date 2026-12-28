/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CosetCoordinates

/-!
# Counting the unrestricted row in the kernel
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

theorem kernel_band (hj : Function.Injective j) (h : Lifts j 0 A)
    (sole : Sole A R) (empty : A ∩ R = ∅) (h2 : (2 : ZMod p) ≠ 0) :
    Nonempty (Band j A R 0 (A.card*(A.card+1)/2) True) := by
  obtain ⟨P,T,_,eq,_⟩ := h.chart R
  have inj := lift_injective hj 0
  have pa : P.card = A.card := by rw [← eq,card_image_of_injective _ inj]
  let X := sums P id
  have hx : 0 ∈ X := zero_mem_sums _ _
  have lx : P.card * (P.card+1) ≤ 2*(X.card-1) := by
    rw [← card_erase_of_mem hx]
    apply field_sum_count h2 (notMem_erase _ _)
    intro S hs hn
    refine mem_erase.mpr ⟨?_,mem_sums.mpr ⟨_,hs,rfl⟩⟩
    intro zero
    have same := sole (S.image (liftMap j 0)) ((image_mono _ hs).trans eq.subset)
      (by rw [lift_sum hj,zero,empty]; simp)
    rw [empty] at same
    exact (hn.image _).ne_empty same
  have val : A.card*(A.card+1)/2+1 ≤ X.card := by
    rw [← pa]
    have := card_pos.mpr (show X.Nonempty from ⟨0,hx⟩)
    omega
  refine ⟨⟨X,(min_le_right _ _).trans val,fun _ => val,?_,?_⟩⟩
  · intro _
    exact ⟨0,hx,by simp [empty]⟩
  · intro z hz
    obtain ⟨S,hs,rfl⟩ := mem_sums.mp hz
    refine ⟨_,(image_mono _ hs).trans eq.subset,?_,fun _ => trivial⟩
    rw [lift_sum hj,smul_zero]
    rfl

#print axioms kernel_band

end Arxiv.«2612.03591».Fibres
