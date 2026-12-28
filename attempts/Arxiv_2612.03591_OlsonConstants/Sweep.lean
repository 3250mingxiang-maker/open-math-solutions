/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Block

/-!
# Following a solution in the block corresponding to its first rows
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

def exhaust (n d : ℕ) : List Row → ℕ → ℕ → ℕ → Bool
  | [],k,_,u => (u &&& levels n d k) == 0
  | r::rs,k,a,u =>
      if u == 0 || rs.length+1+d < k then true
      else if k == 0 then (u &&& levels n d k) == 0
      else exhaust n d rs k a u &&
        (let b := move a r.lanes
         let v := move u r.lanes
         exhaust n d rs (k-1) (a ||| b) ((u ||| v) &&& (a ^^^ b)))

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {f : List ℕ} (h : Labels f G) {A P : Finset G}

theorem sweep {w : G → G} {rows : List Row} (ok : valid f rows = true)
    (inj : Set.InjOn (h.code ∘ w) (A : Set G))
    (one : ∀ B ⊆ A, ∃ x : G, (reps B w x).card = 1)
    {d j t : ℕ} (offset : j < 2^d) (lt : t ≤ d) (level : AtLevel f.prod d j t)
    {rs : List Row} {a u : ℕ} (inside : ∀ r ∈ rs, r ∈ rows)
    (sub : P ⊆ A) (state : Slot h j w P a u)
    (keys : ∀ x ∈ A \ P, h.code (w x) ∈ rs.map Row.tag) :
    exhaust f.prod d (rs.map (inflate f.prod d)) ((A \ P).card+t) a u = false := by
  have nonzero {B : Finset G} {s v : ℕ} (sb : B ⊆ A) (ac : Slot h j w B s v) :
      v &&& levels f.prod d t ≠ 0 := by
    obtain ⟨x,hx⟩ := one B sb
    intro he
    have ha := (ac x).2.mpr hx
    have good : (v &&& levels f.prod d t).testBit (f.prod*j+h.code x) = true := by
      rw [Nat.testBit_and,ha,level _ (h.finite x)]
      rfl
    simp [he] at good
  induction rs generalizing P a u with
  | nil =>
    have ht := positions h inj keys
    rw [List.length_nil] at ht
    simp [exhaust,nonzero sub state,show (A \ P).card = 0 by omega]
  | cons r rs ih =>
    have ht := positions h inj keys
    rw [List.length_cons] at ht
    have tail (t : Row) (hm : t ∈ rs) : t ∈ rows :=
      inside t (List.mem_cons_of_mem _ hm)
    have nz := nonzero sub state
    have neu : u ≠ 0 := fun he => nz (by simp [he])
    rw [List.map_cons,exhaust,ite_eq_right (by simp [neu];omega)]
    split
    · next eq =>
      have e : (A \ P).card = 0 := by have := beq_iff_eq.mp eq;omega
      simp [e,nz]
    by_cases hit : ∃ i ∈ A \ P, r.tag = h.code (w i)
    · obtain ⟨i,hi,he⟩ := hit
      obtain ⟨ha,hp⟩ := mem_sdiff.mp hi
      have next := slot_add h ok (inside r (by simp)) he hp offset state
      have avail : ∀ z ∈ A \ insert i P, h.code (w z) ∈ rs.map Row.tag := by
        intro z hmem
        simp only [mem_sdiff,mem_insert,not_or] at hmem
        have inp := keys z (mem_sdiff.mpr ⟨hmem.1,hmem.2.2⟩)
        rw [List.map_cons,List.mem_cons] at inp
        exact inp.resolve_left (fun eq => hmem.2.1 (inj hmem.1 ha (eq.trans he)))
      have hnew := ih tail (insert_subset ha sub) next avail
      have pos := card_pos.mpr (show (A \ P).Nonempty from ⟨i,hi⟩)
      rw [card_sdiff_of_subset (insert_subset ha sub),card_insert_of_notMem hp,
        show A.card-(P.card+1)+t=(A \ P).card+t-1 by rw [card_sdiff_of_subset sub] at *;omega] at hnew
      exact Bool.and_eq_false_iff.mpr (Or.inr hnew)
    · have avail : ∀ z ∈ A \ P, h.code (w z) ∈ rs.map Row.tag := by
        intro z hz
        have inp := keys z hz
        rw [List.map_cons,List.mem_cons] at inp
        exact inp.resolve_left (fun eq => hit ⟨z,hz,eq.symm⟩)
      exact Bool.and_eq_false_iff.mpr (Or.inl (ih tail sub state avail))

#print axioms sweep

end Arxiv.«2612.03591».Exhaust.Packed
