/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Deletion

/-!
Bounds from an earlier stage of deletion. Even a difference of two arbitrary
subset sums of the deleted positions is a direction of controlled boundary.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Support

open Finset

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]

theorem boundary_difference (X : Finset G) (a b : G) :
    boundary X (a-b) = (shift X a \ shift X b).card := by
  have he : shift (shift X (a-b) \ X) b = shift X a \ shift X b := by
    ext x
    simp only [mem_shift, mem_sdiff]
    rw [show x-b-(a-b)=x-a by abel]
  rw [← he,shift_card]
  rfl

theorem boundary_two_shifts {X Y : Finset G} {a b : G}
    (ha : shift X a ⊆ Y) (hb : shift X b ⊆ Y) :
    boundary X (a-b) + X.card ≤ Y.card := by
  rw [boundary_difference]
  have h : (shift X a \ shift X b) ⊆ Y \ shift X b :=
    fun _ hx => mem_sdiff.mpr ⟨ha (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have ht := card_sdiff_add_card_eq_card hb
  rw [shift_card] at ht
  exact (Nat.add_le_add_right (card_le_card h) _).trans ht.le

variable [DecidableEq ι] {A B : Finset ι} {w : ι → G}

/-- Translate the current proper support by any subset sum of older terms. -/
theorem core_translate (ha : FreeWeights A w) (hb : B ⊆ A)
    {y : G} (hy : y ∈ sums (A \ B) w) :
    shift (core B w) y ⊆ core A w := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨U,hu,rfl⟩ := mem_sums.mp hy
  obtain ⟨hmem,hmiss⟩ := mem_sdiff.mp hz
  obtain ⟨V,hv,rfl⟩ := mem_sums.mp hmem
  have hvn : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hmiss
    exact hmiss (mem_insert_self _ _)
  have hp : (B \ V).Nonempty := by
    by_contra h
    have he := Subset.antisymm hv (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h))
    exact hmiss (mem_insert_of_mem (mem_singleton.mpr (by rw [he])))
  have hd : Disjoint U V :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hu h1)).2 (hv h2)
  rw [← sum_union hd]
  refine core_mem_of_proper ha (union_subset (hu.trans sdiff_subset) (hv.trans hb))
    (hvn.mono subset_union_right) ?_
  obtain ⟨j,hj⟩ := hp
  obtain ⟨hjB,hjV⟩ := mem_sdiff.mp hj
  have hjU : j ∉ U := fun h => (mem_sdiff.mp (hu h)).2 hjB
  exact ⟨j,mem_sdiff.mpr ⟨hb hjB,by simp [hjU,hjV]⟩⟩

/-- The earlier support budget bounds the boundary of any such difference. -/
theorem history_bound (ha : FreeWeights A w) (hb : B ⊆ A) (hne : B.Nonempty)
    {y z : G} (hy : y ∈ sums (A \ B) w) (hz : z ∈ sums (A \ B) w) :
    boundary (core B w) (y-z) + (sums B w).card ≤ (sums A w).card := by
  have hf : FreeWeights B w := fun T ht => ha T (ht.trans hb)
  have h1 := core_card ha (hne.mono hb)
  have h2 := core_card hf hne
  have h3 := boundary_two_shifts (core_translate ha hb hy) (core_translate ha hb hz)
  omega

theorem history_term (ha : FreeWeights A w) (hb : B ⊆ A) (hne : B.Nonempty)
    {i : ι} (hi : i ∈ A \ B) :
    boundary (core B w) (w i) + (sums B w).card ≤ (sums A w).card := by
  have hs : w i ∈ sums (A \ B) w :=
    mem_sums.mpr ⟨{i},singleton_subset_iff.mpr hi,by simp⟩
  simpa using history_bound ha hb hne hs (zero_mem_sums _ w)

omit [DecidableEq ι] in
/-- Improve a list of assigned overlap lower bounds using additional
bounds on selected directions. Each direction contributes only the larger
of the two estimates. -/
theorem corrected_overlap (X D T : Finset G) (hz : 0 ∉ D) (ht : T ⊆ D)
    (old extra : G → ℕ)
    (h1 : ∀ a ∈ D, old a ≤ (X ∩ shift X a).card)
    (h2 : ∀ a ∈ T, extra a ≤ (X ∩ shift X a).card) :
    (∑ a ∈ D, old a) + (∑ a ∈ T, (extra a - old a)) ≤ X.card * (X.card-1) := by
  let rest (a : G) := (X ∩ shift X a).card - old a
  have he : (∑ a ∈ D, old a) + (∑ a ∈ D, rest a) =
      ∑ a ∈ D, (X ∩ shift X a).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a ha => Nat.add_sub_of_le (h1 a ha)
  have hle : (∑ a ∈ T, (extra a - old a)) ≤ ∑ a ∈ D, rest a := by
    refine le_trans ?_ (sum_le_sum_of_subset ht)
    exact sum_le_sum fun a ha => Nat.sub_le_sub_right (h2 a ha) _
  exact le_trans (Nat.add_le_add_left hle _) (he.le.trans (total_overlap X D hz))

#print axioms boundary_difference
#print axioms boundary_two_shifts
#print axioms core_translate
#print axioms history_bound
#print axioms history_term
#print axioms corrected_overlap

end Arxiv.«2612.03591».Support
