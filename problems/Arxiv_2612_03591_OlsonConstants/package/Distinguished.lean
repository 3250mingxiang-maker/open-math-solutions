/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Triple
public import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# A distinguished representation stays unique on each part
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

def Sole (A R : Finset G) : Prop :=
  ∀ S ⊆ A, (∑ z ∈ S, z) = ∑ z ∈ A ∩ R, z → S = A ∩ R

omit [AddCommGroup G] in
theorem separate {X Y U V : Finset G} (h : Disjoint A B)
    (hx : X ⊆ A) (hy : Y ⊆ B) (hu : U ⊆ A) (hv : V ⊆ B)
    (eq : X ∪ Y = U ∪ V) : X = U ∧ Y = V := by
  have hd := disjoint_left.mp h
  constructor
  · ext z
    constructor
    · intro hz
      exact (mem_union.mp (eq ▸ mem_union_left Y hz)).resolve_right
        (fun hb => hd (hx hz) (hv hb))
    · intro hz
      exact (mem_union.mp (eq.symm ▸ mem_union_left V hz)).resolve_right
        (fun hb => hd (hu hz) (hy hb))
  · ext z
    constructor
    · intro hz
      exact (mem_union.mp (eq ▸ mem_union_right X hz)).resolve_left
        (fun ha => hd (hu ha) (hy hz))
    · intro hz
      exact (mem_union.mp (eq.symm ▸ mem_union_right U hz)).resolve_left
        (fun ha => hd (hx ha) (hv hz))

theorem parts (h : Disjoint A B) (sole : Sole (A ∪ B) R)
    {X Y : Finset G} (hx : X ⊆ A) (hy : Y ⊆ B)
    (eq : (∑ z ∈ X, z) + ∑ z ∈ Y, z = ∑ z ∈ (A ∪ B) ∩ R, z) :
    X = A ∩ R ∧ Y = B ∩ R := by
  have ev := sole (X ∪ Y) (union_subset_union hx hy) (by
    rw [sum_union (h.mono hx hy),eq])
  rw [union_inter_distrib_right] at ev
  exact separate h hx hy inter_subset_left inter_subset_left ev

theorem Sole.subset (sole : Sole B R) (sub : A ⊆ B) : Sole A R := by
  intro X hx eq
  have un : A ∪ (B \ A) = B := union_sdiff_of_subset sub
  have hd : Disjoint A (B \ A) := disjoint_sdiff
  have subcase : Sole (A ∪ (B \ A)) R := by rw [un]; exact sole
  refine (parts hd subcase hx (inter_subset_left (s₁ := B \ A) (s₂ := R)) ?_).1
  rw [eq,union_inter_distrib_right,sum_union (hd.mono inter_subset_left inter_subset_left)]

#print axioms separate
#print axioms parts
#print axioms Sole.subset

end Arxiv.«2612.03591».Fibres
