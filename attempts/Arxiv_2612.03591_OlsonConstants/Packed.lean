/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Sweep
public import Factors

/-!
# Combining the two parts of the packed search
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

def run (n b k : ℕ) (rows : List Row) : Bool :=
  let rs := rows.take b
  let d := rs.length
  let (a,u) := initial n rs
  exhaust n d ((rows.drop b).map (inflate n d)) k a u

def check (f : List ℕ) (b k : ℕ) : Bool :=
  let rows := guess f
  valid f rows && run f.prod b k rows

variable {G : Type*} [AddCommGroup G] {f : List ℕ}

theorem packed_exclusion (h : Labels f G) {rows : List Row} (ok : valid f rows = true)
    {k b : ℕ} (proof : run f.prod b k rows = true) (A : Finset G)
    (size : A.card = k) : ¬IsZeroSumFree A := by
  classical
  intro hf
  let head := rows.take b
  let tail := rows.drop b
  let w := representative h
  have decomp : head ++ tail = rows := List.take_append_drop b rows
  let B := A.filter (fun x => h.code (w x) ∈ head.map Row.tag)
  have sub : B ⊆ A := filter_subset _ _
  have keys : ∀ x ∈ B, h.code (w x) ∈ head.map Row.tag := fun _ hx => (mem_filter.mp hx).2
  have part : ∀ r ∈ head, r ∈ rows := fun r hr => decomp ▸ List.mem_append_left tail hr
  have rest : ∀ r ∈ tail, r ∈ rows := fun r hr => decomp ▸ List.mem_append_right head hr
  have avail : ∀ x ∈ A \ B, h.code (w x) ∈ tail.map Row.tag := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    have full : h.code (w x) ∈ rows.map Row.tag := rep_keys h hf ok x ha
    rw [← decomp,List.map_append,List.mem_append] at full
    exact full.resolve_left (fun he => hb (mem_filter.mpr ⟨ha,he⟩))
  have inj := rep_inj h hf
  obtain ⟨j,hj,le,level,start⟩ := block h ok inj part sub keys
  have result := sweep h ok inj (rep_unique h hf) hj le level rest sub start avail
  rw [card_sdiff_add_card_eq_card sub,size] at result
  exact Bool.false_ne_true (result.symm.trans proof)

theorem packed_checked (h : Labels f G) {k b : ℕ} (proof : check f b k = true)
    (A : Finset G) (size : A.card = k) : ¬ IsZeroSumFree A := by
  obtain ⟨ok,done⟩ := Bool.and_eq_true_iff.mp proof
  exact packed_exclusion h ok done A size

#print axioms packed_exclusion
#print axioms packed_checked

end Arxiv.«2612.03591».Exhaust.Packed
