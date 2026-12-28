/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PartitionRows

/-!
# Orienting the nonzero rows toward a chosen set of labels
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q] {π : G →+ Q}
  {U : Finset Q} {q : Q}

theorem signed_rows (π : G →+ Q) (U : Finset Q)
    (cover : ∀ q : Q, q = 0 ∨ q ∈ U ∨ -q ∈ U)
    (hf : IsZeroSumFree A) :
    ∃ D R : Finset G, D.card = A.card ∧ Sole D R ∧
      collect π D (insert 0 U) = D ∧
      (∀ q : Q, q = -q → row π D q ∩ R = ∅) := by
  let B := A.filter fun z => π z ∉ insert 0 U
  let w := signed B (id : G → G)
  obtain ⟨size,_,marked⟩ := reorient hf (show B ⊆ A from filter_subset _ _)
  refine ⟨A.image w,B.image w,size,marked,collect_all ?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    by_cases hit : u ∈ B
    · have miss := (mem_filter.mp hit).2
      rw [mem_insert,not_or] at miss
      have neg := ((cover (π u)).resolve_left miss.1).resolve_left miss.2
      simpa only [w,signed,hit,↓reduceIte,id_eq,map_neg] using
        (mem_insert_of_mem neg : -π u ∈ insert 0 U)
    · have good : π u ∈ insert 0 U := by
        by_contra bad
        exact hit (mem_filter.mpr ⟨hu,bad⟩)
      simpa only [w,signed,hit,↓reduceIte,id_eq] using good
  · intro q fixed
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨on,mem⟩ := mem_inter.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp mem
    have eq := (mem_filter.mp on).2
    simp only [w,signed,hu,↓reduceIte,id_eq,map_neg] at eq
    have eq' : π u = q := by rw [← neg_neg (π u),eq,← fixed]
    have no := (mem_filter.mp hu).2
    rw [eq',mem_insert,not_or] at no
    exact no.2 (fixed.symm ▸ (((cover q).resolve_left no.1).resolve_left no.2) : q ∈ U)

#print axioms signed_rows

end Arxiv.«2612.03591».Fibres
