/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MarkedBand

/-!
# Offsets of a row and its distinguished subset
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

def Lifts (j : ZMod p →+ G) (x : G) (A : Finset G) : Prop :=
  ∀ z ∈ A, ∃ t, x + j t = z

def liftMap (j : ZMod p →+ G) (x : G) (t : ZMod p) : G := x + j t

omit [DecidableEq G] in
theorem lift_injective (hj : Function.Injective j) (x : G) :
    Function.Injective (liftMap j x) :=
  fun _ _ h => hj (add_left_cancel h)

theorem lift_sum (hj : Function.Injective j) (x : G) (P : Finset (ZMod p)) :
    (∑ z ∈ P.image (liftMap j x), z) = P.card • x + j (∑ t ∈ P, t) := by
  rw [sum_image (lift_injective hj x).injOn]
  simp only [liftMap,sum_add_distrib,sum_const,map_sum]

theorem Lifts.chart (h : Lifts j x A) (R : Finset G) :
    ∃ P T : Finset (ZMod p), T ⊆ P ∧
      P.image (liftMap j x) = A ∧ T.image (liftMap j x) = A ∩ R := by
  let P := univ.filter fun t => liftMap j x t ∈ A
  let T := P.filter fun t => liftMap j x t ∈ R
  refine ⟨P,T,filter_subset _ _,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp ht).2
    · intro hz
      obtain ⟨t,rfl⟩ := h z hz
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨ht',hr⟩ := mem_filter.mp ht
      exact mem_inter.mpr ⟨(mem_filter.mp ht').2,hr⟩
    · intro hz
      obtain ⟨ha,hr⟩ := mem_inter.mp hz
      obtain ⟨t,rfl⟩ := h z ha
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hr⟩,rfl⟩

theorem chosen_lift (hj : Function.Injective j) (h : Lifts j x A) (R : Finset G) :
    ∃ t, (A ∩ R).card • x + j t = ∑ z ∈ A ∩ R, z := by
  obtain ⟨P,T,_,_,e⟩ := h.chart R
  refine ⟨∑ t ∈ T, t,?_⟩
  rw [← e,card_image_of_injective _ (lift_injective hj x),lift_sum hj]

#print axioms lift_injective
#print axioms lift_sum
#print axioms Lifts.chart
#print axioms chosen_lift

end Arxiv.«2612.03591».Fibres
