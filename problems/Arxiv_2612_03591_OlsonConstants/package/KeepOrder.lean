/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FixedBound

/-!
# Preserving the exact involution count inside a subgroup
-/

@[expose] public section

namespace Arxiv.«2612.03591».Schedules

open Finset Support Moment Growth Threshold Tariffs Rates

variable {G : Type} [AddCommGroup G] [DecidableEq G] {C : Finset G}

theorem restrict_fixed (L : AddSubgroup G) [Fintype L] (hL : (C : Set G) ⊆ L)
    (hc : IsZeroSumFree C) :
    ∃ B : Finset L, B.card = C.card ∧ IsZeroSumFree B ∧
      (involutions B).card = (involutions C).card ∧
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
  have iv : (involutions B).image L.subtype = involutions C := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,fix⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,?_⟩
      · rw [← eq]
        exact mem_image_of_mem _ hy
      rw [← map_neg]
      exact congrArg _ fix
    intro hx
    obtain ⟨hx,fix⟩ := mem_filter.mp hx
    rw [← eq] at hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [← map_neg] at fix
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,Subtype.ext fix⟩,rfl⟩
  have cnt : (involutions B).card = (involutions C).card :=
    by rw [← iv,card_image_of_injective _ (show Function.Injective L.subtype from Subtype.val_injective)]
  refine ⟨B,size,hb,cnt,m,fun h => top_unique ?_⟩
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

#print axioms restrict_fixed

end Arxiv.«2612.03591».Schedules
