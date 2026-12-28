/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import JoinBands
public import PartitionRows

/-!
# Summing bounds over any finite family of row labels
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

theorem empty_band (j : ZMod p →+ G) (R : Finset G) (u : Prop) (h : u) :
    Nonempty (Band j ∅ R 0 0 u) := by
  refine ⟨⟨{0},(min_le_right _ _).trans (by simp),by simp,?_,?_⟩⟩
  · exact fun _ => ⟨0,by simp,by simp⟩
  · intro z hz
    rw [mem_singleton] at hz
    exact ⟨∅,Subset.rfl,by simp [hz],fun _ => h⟩

theorem sum_bands (hj : Function.Injective j) (sole : Sole A R)
    (base : Q → G) (cost : Q → ℕ) (matchAt : Q → Prop)
    (localBand : ∀ q ∈ U, Nonempty (Band j (row π A q) R (base q) (cost q) (matchAt q))) :
    Nonempty (Band j (collect π A U) R (∑ q ∈ U, base q) (∑ q ∈ U, cost q)
      (∀ q ∈ U, matchAt q)) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [collect_zero,sum_empty,sum_empty]
    exact empty_band _ _ _ (by simp)
  | @insert q U miss ih =>
    obtain ⟨a⟩ := localBand q (mem_insert_self _ _)
    obtain ⟨b⟩ := ih (fun s hs => localBand s (mem_insert_of_mem hs))
    rw [collected,sum_insert miss,sum_insert miss,forall_mem_insert]
    exact band_union hj (separated miss)
      (sole.subset (union_subset row_sub collect_sub)) a b

#print axioms empty_band
#print axioms sum_bands

end Arxiv.«2612.03591».Fibres
