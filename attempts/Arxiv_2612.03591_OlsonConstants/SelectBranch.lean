/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import DualBranch

/-!
# Following a hypothetical solution into one of the two halves
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}
  {r : Row} {rs : List Row}

theorem select_branch (ok : valid f rows = true) (hr : r ∈ rows)
    (step : j < m) (cap : f.prod ≤ 128) (free : IsZeroSumFree A) (sub : P ⊆ A)
    (keys : keysIn h A P (r::rs)) (rep : Represents h P (A \ P).card (frame j x)) :
    ∃ B ⊆ A, (A \ B).card ≤ (A \ P).card ∧ keysIn h A B rs ∧
      ∃ i < m+m, Represents h B (A \ B).card (frame i (branch m x r)) := by
  have inj := rep_inj h free
  by_cases hit : ∃ v ∈ A \ P, r.tag = tag h v
  · obtain ⟨v,hv,key⟩ := hit
    obtain ⟨ha,hp⟩ := mem_sdiff.mp hv
    have part := insert_subset ha sub
    have eq : (A \ P).card = (A \ insert v P).card+1 := by
      have le := card_le_card part
      rw [card_insert_of_notMem hp] at le
      rw [card_sdiff_of_subset sub,card_sdiff_of_subset part,card_insert_of_notMem hp]
      omega
    rw [eq] at rep
    refine ⟨insert v P,part,by omega,?_,m+j,by omega,
      take_direction h ok hr key hp step cap rep⟩
    intro y hy
    simp only [mem_sdiff,mem_insert,not_or] at hy
    have inp := keys y (mem_sdiff.mpr ⟨hy.1,hy.2.2⟩)
    rw [List.map_cons,List.mem_cons] at inp
    exact inp.resolve_left (fun q => hy.2.1 (inj hy.1 ha (q.trans key)))
  refine ⟨P,sub,le_rfl,?_,j,by omega,by rwa [branch_skip x r step]⟩
  intro y hy
  have inp := keys y hy
  rw [List.map_cons,List.mem_cons] at inp
  exact inp.resolve_left (fun q => hit ⟨_,hy,q.symm⟩)

#print axioms select_branch

end Arxiv.«2612.03591».Exhaust.Batch
