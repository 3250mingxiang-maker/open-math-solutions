/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Population
public import CurveLower
public import Itinerary

/-!
# Discarding prefixes by support size and uniqueness
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

def extendState (a u : ℕ) (r : Row) : ℕ × ℕ :=
  let b := move a r.lanes
  (a ||| b,(u ||| move u r.lanes) &&& (a ^^^ b))

def viable (n k a u : ℕ) : Bool :=
  u != 0 && decide (population n a + Tariffs.proposed k ≤ n+1)

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {f : List ℕ}
  (h : Labels f G) {A P : Finset G} {a u : ℕ} {w : G → G}

omit [DecidableEq G] in
theorem full_labels (size : f.prod = Fintype.card G) :
    univ.image h.code = range f.prod := by
  refine eq_of_subset_of_card_le ?_ ?_
  · rintro _ hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (h.finite x)
  · rw [card_image_of_injective _ h.injective,card_univ,card_range,size]

theorem accounts_bound (size : f.prod = Fintype.card G) (state : Accounts h w P a u) :
    population f.prod a ≤ (sums P w).card := by
  apply (population_le _ _).trans
  rw [← card_image_of_injective (sums P w) h.injective]
  apply card_le_card
  intro i hi
  obtain ⟨mem,hit⟩ := mem_filter.mp hi
  rw [← full_labels h size] at mem
  obtain ⟨x,_,rfl⟩ := mem_image.mp mem
  exact mem_image.mpr ⟨x,(sums_iff_card_pos _ _ _).mpr ((state x).1.mp hit),rfl⟩

omit [Fintype G] in
theorem rep_support (sub : P ⊆ A) :
    (sums P (representative h)).card = (sums P id).card := by
  let R := A.filter (fun x => h.code (-x) < h.code x)
  have eq : sums P (representative h) = sums P (signed R id) := by
    have el (S : Finset G) (hs : S ⊆ P) :
        ∑ i ∈ S, representative h i = ∑ i ∈ S, signed R id i := by
      refine sum_congr rfl fun i hi => ?_
      simp [representative,signed,R,sub (hs hi)]
    ext y
    exact ⟨fun m => by
      obtain ⟨S,s,rfl⟩ := mem_sums.mp m
      exact mem_sums.mpr ⟨S,s,(el S s).symm⟩,fun m => by
      obtain ⟨S,s,rfl⟩ := mem_sums.mp m
      exact mem_sums.mpr ⟨S,s,el S s⟩⟩
  rw [eq,Threshold.restricted_signs]

theorem viable_state (size : f.prod = Fintype.card G) (small : A.card ≤ 250)
    (hf : IsZeroSumFree A) (sub : P ⊆ A) (state : Accounts h (representative h) P a u) :
    viable f.prod (A \ P).card a u = true := by
  have count := accounts_bound h size state
  rw [rep_support h sub] at count
  have nz : u ≠ 0 := by
    obtain ⟨x,hx⟩ := rep_unique h hf P sub
    intro e
    have := (state x).2.mpr hx
    simp [e] at this
  have lower := Tariffs.proposed_prior G (A \ P)
    ((card_le_card sdiff_subset).trans_lt (by omega)) (fun _ hx => hf _ (hx.trans sdiff_subset))
  have limit := prefix_card hf sub
  have := card_le_univ (sums A id)
  have enough : population f.prod a + Tariffs.proposed (A \ P).card ≤ f.prod+1 := by omega
  simp [viable,nz,enough]

#print axioms full_labels
#print axioms accounts_bound
#print axioms rep_support
#print axioms viable_state

end Arxiv.«2612.03591».Exhaust.Orbit
