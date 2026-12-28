/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Panel

/-!
# Finding the block for a prescribed subset of the first rows
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

variable {f : List ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
  (h : Labels f G) {B A : Finset G}

theorem block {rows : List Row} (ok : valid f rows = true)
    {w : G → G} (inj : Set.InjOn (h.code ∘ w) (A : Set G))
    {rs : List Row} (inside : ∀ r ∈ rs, r ∈ rows)
    (sub : B ⊆ A) (keys : ∀ x ∈ B, h.code (w x) ∈ rs.map Row.tag) :
    ∃ j < 2^rs.length, B.card ≤ rs.length ∧ AtLevel f.prod rs.length j B.card ∧
      Ready h j w B rs := by
  induction rs generalizing B with
  | nil =>
    have emp : B = ∅ := eq_empty_of_forall_notMem (fun x hx => by simpa using keys x hx)
    subst B
    refine ⟨0,by simp,by simp,?_,?_⟩
    · intro y hy
      simp [levels,top_bit,hy]
    · intro y
      simpa [initial] using account_empty h w y
  | cons r rs ih =>
    have tail (t : Row) (hm : t ∈ rs) : t ∈ rows :=
      inside t (List.mem_cons_of_mem _ hm)
    by_cases hit : ∃ i ∈ B, r.tag = h.code (w i)
    · obtain ⟨i,hi,he⟩ := hit
      have avail : ∀ t ∈ B.erase i, h.code (w t) ∈ rs.map Row.tag := by
        intro t hmem
        obtain ⟨ne,ht⟩ := mem_erase.mp hmem
        have inp := keys t ht
        rw [List.map_cons,List.mem_cons] at inp
        exact inp.resolve_left (fun eq => ne (inj (sub ht) (sub hi) (eq.trans he)))
      obtain ⟨j,hj,lt,level,ready⟩ := ih tail ((erase_subset _ _).trans sub) avail
      refine ⟨j+2^rs.length,by rw [List.length_cons,pow_succ];omega,?_,?_,?_⟩
      · rw [List.length_cons,← card_erase_add_one hi]
        omega
      · rw [List.length_cons,← card_erase_add_one hi]
        exact level_take level
      · exact (insert_erase hi) ▸ slot_take h ok (inside r (by simp)) he
          (notMem_erase _ _) hj ready
    · have avail : ∀ t ∈ B, h.code (w t) ∈ rs.map Row.tag := by
        intro t ht
        have inp := keys t ht
        rw [List.map_cons,List.mem_cons] at inp
        exact inp.resolve_left (fun eq => hit ⟨t,ht,eq.symm⟩)
      obtain ⟨j,hj,lt,level,ready⟩ := ih tail sub avail
      exact ⟨j,by rw [List.length_cons,pow_succ];omega,by rw [List.length_cons];omega,
        level_skip level,slot_skip h r hj ready⟩

#print axioms block

end Arxiv.«2612.03591».Exhaust.Packed
