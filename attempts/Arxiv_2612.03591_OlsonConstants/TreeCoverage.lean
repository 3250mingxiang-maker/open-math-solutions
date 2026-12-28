/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PartitionTree

/-!
# Following a putative completion through every splitting strategy
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {a u k : ℕ} {rows rs : List Row} {adj : ℕ → ℕ → Bool}

theorem guide_complete (ok : valid f rows = true) (size : f.prod = Fintype.card G)
    (small : A.card ≤ 250) (hf : IsZeroSumFree A) (pass : Admissible h A adj)
    (g : Guide) (k : ℕ) :
    Accurate h A rows k (fun rs a u => clear adj f.prod k rs a u g) := by
  induction g generalizing k with
  | stop =>
    intro P sub rs a u inside need keys state
    have bad := final_position h ok size small hf pass sub inside need keys state
    simp [clear,explore,bad]
  | fork l t lhs rhs =>
    intro P sub rs a u inside need keys state
    cases rs with
    | nil =>
      have bad := final_position h ok size small hf pass sub inside need keys state
      simp [clear,explore,bad]
    | cons r rs =>
      have tail : ∀ s ∈ rs, s ∈ rows := fun s x => inside s (List.mem_cons_of_mem _ x)
      change clear adj f.prod k (r::rs) a u (.fork l t) = false
      rw [clear,explore,List.all_append,Bool.and_eq_false_iff]
      by_cases hit : ∃ v ∈ A \ P, r.tag = tag h v
      · right
        obtain ⟨v,hv,key⟩ := hit
        obtain ⟨ha,hp⟩ := mem_sdiff.mp hv
        have part := insert_subset ha sub
        have eq : (A \ insert v P).card = k-1 := by
          rw [card_sdiff_of_subset sub] at need
          rw [card_sdiff_of_subset part,card_insert_of_notMem hp]
          omega
        refine rhs (k-1) _ part _ _ _ (fun s hs => tail s (List.mem_filter.mp hs).1) eq ?_
          (account_step h ok (inside r List.mem_cons_self) key hp state)
        intro y hy
        simp only [mem_sdiff,mem_insert,not_or] at hy
        have inp := keys y (mem_sdiff.mpr ⟨hy.1,hy.2.2⟩)
        rw [List.map_cons,List.mem_cons] at inp
        obtain ⟨s,hs,e⟩ := List.mem_map.mp
          (inp.resolve_left (fun q => hy.2.1 (rep_inj h hf hy.1 ha (q.trans key))))
        exact List.mem_map.mpr ⟨s,List.mem_filter.mpr
          ⟨hs,by rw [key,e]; exact pass _ ha _ hy.1 (Ne.symm hy.2.1)⟩,e⟩
      · left
        refine lhs k _ sub _ _ _ tail need ?_ state
        intro y hy
        have inp := keys y hy
        rw [List.map_cons,List.mem_cons] at inp
        exact inp.resolve_left (fun q => hit ⟨_,hy,q.symm⟩)

#print axioms guide_complete

end Arxiv.«2612.03591».Exhaust.Batch
