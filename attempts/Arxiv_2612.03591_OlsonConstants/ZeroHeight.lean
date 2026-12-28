/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Mirror
public import Settlement

/-!
# Full fibres supplied by the zero-height terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage Growth

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A : Finset G} {f : G → G × ℤ} {q : ℕ} {p : G →+ ZMod q}

def ground (A : Finset G) (f : G → G × ℤ) : Finset G := A.filter fun i => (f i).2 = 0

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem ground_card (A : Finset G) (f : G → G × ℤ) :
    (ground A f).card = zeros A f := rfl

omit [Fintype G] [DecidableEq G] in
theorem ground_weight (A : Finset G) (f : G → G × ℤ) :
    weight (ground A f) f = 0 := by
  change AddMonoidHom.snd G ℤ (∑ i ∈ ground A f, f i) = _
  rw [map_sum]
  exact sum_eq_zero (fun _ hi => (mem_filter.mp hi).2)

theorem kernel_full (ha : IsZeroSumFree A) (align : Oriented A p f)
    (sat : Nat.card p.ker/2 = zeros A f)
    (good : Even (Nat.card p.ker) ∨ 3 ≤ zeros A f) :
    Fills p (ground A f) f 0 0 := by
  let L := p.ker
  let I := ground A f
  have hf : IsZeroSumFree I := fun _ h => ha _ (h.trans (filter_subset _ _))
  have sub : (I : Set G) ⊆ L := by
    intro i hi
    obtain ⟨h,hz⟩ := mem_filter.mp hi
    change p i = 0
    rw [← align.2.2.1 i h hz,align.1 i h,hz,Int.cast_zero]
  obtain ⟨B,he,hb,hm,_⟩ := restrict_to L sub hf
  have size : Fintype.card L = Nat.card p.ker := Nat.card_eq_fintype_card.symm
  change B.card = zeros A f at he
  have high := (full_support hb (by rw [size,he,sat]) (by rw [size,he]; exact good)).trans hm
  have all : sums I id = univ.filter (fun i => p i = 0) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,sum_in_group L sub hx⟩
    · rw [size,Nat.card_eq_fintype_card] at high
      exact (fibre_le_kernel p univ 0).trans high
  intro j lo up x hx
  have hj : j = 0 := by omega
  subst j
  rw [Int.cast_zero] at hx
  have hs : x ∈ sums I id := by rw [all]; exact mem_filter.mpr ⟨mem_univ _,hx⟩
  obtain ⟨T,ht,rfl⟩ := mem_sums.mp hs
  apply card_pos.mpr
  refine ⟨T,mem_reps.mpr ⟨ht,?_⟩⟩
  refine Prod.ext ?_ ?_
  · change AddMonoidHom.fst G ℤ (∑ i ∈ T, f i) = ∑ i ∈ T, id i
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ha,he⟩ := mem_filter.mp (ht hi)
    exact align.2.2.1 i ha he
  · change AddMonoidHom.snd G ℤ (∑ i ∈ T, f i) = 0
    rw [map_sum]
    exact sum_eq_zero (fun _ hi => (mem_filter.mp (ht hi)).2)

#print axioms ground_card
#print axioms ground_weight
#print axioms kernel_full

end Arxiv.«2612.03591».Threshold
