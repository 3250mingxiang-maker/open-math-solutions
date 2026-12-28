/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Protect

/-!
# Support bounds in subgroups

Moving to the generated group preserves freeness and the number of terms.
The elementary capacity bounds are needed at every deletion, even before
one has a quadratic support bound.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support
open scoped Pointwise

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {C : Finset G}

theorem lower_image {E : Type*} [AddCommGroup E] [DecidableEq E]
    (f : E →+ G) (hj : Function.Injective f)
    {B : Finset E} (he : B.image f = C) (hc : IsZeroSumFree C) :
    B.card = C.card ∧ IsZeroSumFree B ∧ (sums B id).card ≤ (sums C id).card := by
  subst C
  have sum_image_eq (S : Finset E) : ∑ y ∈ S.image f, id y = f (∑ x ∈ S, id x) := by
    rw [sum_image hj.injOn, map_sum]
    rfl
  refine ⟨(card_image_of_injective _ hj).symm,?_,?_⟩
  · intro S hs hn hz
    exact hc _ (image_mono f hs) (hn.image f)
      ((sum_image_eq S).trans ((congrArg f hz).trans (map_zero f)))
  have h : (sums B id).image f ⊆ sums (B.image f) id := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨S,hs,rfl⟩ := mem_sums.mp hy
    exact mem_sums.mpr ⟨S.image f,image_mono f hs,sum_image_eq S⟩
  simpa only [card_image_of_injective _ hj] using card_le_card h

theorem restrict_to (L : AddSubgroup G) [Fintype L] (hL : (C : Set G) ⊆ L)
    (hc : IsZeroSumFree C) :
    ∃ B : Finset L, B.card = C.card ∧ IsZeroSumFree B ∧
      (sums B id).card ≤ (sums C id).card ∧
      (L ≤ AddSubgroup.closure (C : Set G) → AddSubgroup.closure (B : Set L) = ⊤) := by
  let B : Finset L := univ.filter (fun x => (x : G) ∈ C)
  have eq : B.image L.subtype = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      exact mem_image.mpr ⟨⟨x,hL hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  obtain ⟨size,hb,m⟩ := lower_image L.subtype Subtype.val_injective eq hc
  refine ⟨B,size,hb,m,fun h => top_unique ?_⟩
  let K := AddSubgroup.closure (B : Set L)
  have sub : L ≤ K.map L.subtype := by
    apply h.trans
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ B.image L.subtype by rwa [eq])
    exact ⟨y,AddSubgroup.subset_closure hy,rfl⟩
  intro x _
  obtain ⟨y,hy,e⟩ := sub x.property
  have he : y = x := Subtype.ext e
  exact he ▸ hy

theorem linear_support (hc : IsZeroSumFree C) :
    C.card + 1 ≤ (sums C id).card := by
  simpa using protected_bound hc (empty_subset C) (by simp)

theorem strict_growth (hc : IsZeroSumFree C) {x : G} (hx : x ∈ C) :
    (sums (C.erase x) id).card + 1 ≤ (sums C id).card := by
  simpa using protected_gain hc hx (empty_subset _) (by simp)

theorem half_order [Fintype G] (hc : IsZeroSumFree C) :
    2*C.card ≤ Fintype.card G := by
  by_cases h : (involutions C).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hm,eq⟩ := mem_filter.mp hx
    have hI : ∀ y ∈ ({x} : Finset G), y = -y := by simpa
    have hu := protected_bound hc (singleton_subset_iff.mpr hm) hI
    have h₁ := card_pos.mpr (show C.Nonempty from ⟨x,hm⟩)
    have h₂ := card_le_univ (sums C id)
    rw [card_singleton,pow_one] at hu
    omega
  · have h₁ := count_directions hc
    have h₂ := card_le_univ (directions C)
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at h₁
    omega

theorem four_sums (hc : IsZeroSumFree C) (hk : 2 ≤ C.card) :
    4 ≤ (sums C id).card := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hk
  have hn : (0 : G) ∉ C := fun h => not_isZeroSumFree_of_zero_mem h hc
  have xn : x ≠ 0 := fun h => hn (h ▸ hx)
  have yn : y ≠ 0 := fun h => hn (h ▸ hy)
  have hsub : ({x,y} : Finset G) ⊆ C := insert_subset hx (singleton_subset_iff.mpr hy)
  have pn : x+y ≠ 0 := by simpa [ne] using hc _ hsub (insert_nonempty _ _)
  have hs : ({x+y,x,y,0} : Finset G) ⊆ sums C id := by
    refine insert_subset (mem_sums.mpr ⟨_,hsub,by simp [ne]⟩) ?_
    refine insert_subset (mem_sums.mpr ⟨{x},singleton_subset_iff.mpr hx,by simp⟩) ?_
    refine insert_subset (mem_sums.mpr ⟨{y},singleton_subset_iff.mpr hy,by simp⟩) ?_
    exact singleton_subset_iff.mpr (zero_mem_sums _ _)
  have hsize : ({x+y,x,y,0} : Finset G).card = 4 := by
    have ht : x+y ∉ ({x,y,0} : Finset G) := by simp [xn,yn,pn]
    rw [card_insert_of_notMem ht,card_insert_of_notMem (by simp [ne,xn]),
      card_insert_of_notMem (by simpa),card_singleton]
  exact hsize.ge.trans (card_le_card hs)

#print axioms lower_image
#print axioms restrict_to
#print axioms linear_support
#print axioms strict_growth
#print axioms half_order
#print axioms four_sums

end Arxiv.«2612.03591».Growth
