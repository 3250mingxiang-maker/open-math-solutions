/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PairSelection

/-!
# A uniform bound for every internal restricted sumset
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {k : ℕ}

def picks (A : Finset G) (k : ℕ) : Finset G :=
  (A.powersetCard k).image fun S => ∑ x ∈ S, x

theorem lower_half (one : 1 ≤ k) (small : 2*k ≤ A.card) :
    A.card-1 ≤ (picks A k).card := by
  by_cases single : k = 1
  · subst k
    apply le_trans (Nat.sub_le _ _)
    apply card_le_card
    intro x hx
    exact mem_image.mpr ⟨{x},mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx,by simp⟩,by simp⟩
  obtain ⟨S,sub,size,rich⟩ := pair_select (A := A) (k := A.card+2-k) (by omega) (by omega)
  let C := A \ S
  have ct : C.card = A.card-S.card := card_sdiff_of_subset sub
  apply rich.trans
  apply card_le_card_of_injOn ((∑ i ∈ C, i) + ·) _ (add_right_injective _).injOn
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_colours.mp hz
  obtain ⟨ne,ys⟩ := mem_erase.mp hy
  have nox : x ∉ C := fun h => (mem_sdiff.mp h).2 hx
  have noy : y ∉ insert x C := by
    simp only [mem_insert]
    exact fun h => (mem_sdiff.mp (h.resolve_left ne)).2 ys
  refine mem_image.mpr ⟨insert y (insert x C),mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · exact insert_subset (sub ys) (insert_subset (sub hx) sdiff_subset)
  · rw [card_insert_of_notMem noy,card_insert_of_notMem nox]
    omega
  · rw [sum_insert noy,sum_insert nox]
    simp only [add_assoc,add_comm,add_left_comm]

theorem internal_sums (one : 1 ≤ k) (proper : k < A.card) :
    A.card-1 ≤ (picks A k).card := by
  by_cases small : 2*k ≤ A.card
  · exact lower_half one small
  apply (lower_half (A := A) (k := A.card-k) (by omega) (by omega)).trans
  apply card_le_card_of_injOn (fun z => (∑ i ∈ A, i)-z) _ (fun _ _ _ _ h => by simpa using h)
  intro z hz
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨sub,ct⟩ := mem_powersetCard.mp hs
  refine mem_image.mpr ⟨A \ S,mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,
    eq_sub_of_add_eq (sum_sdiff sub)⟩
  rw [card_sdiff_of_subset sub]
  omega

#print axioms lower_half
#print axioms internal_sums

end Arxiv.«2612.03591».Matchings
