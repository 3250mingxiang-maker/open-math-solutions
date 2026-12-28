/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Support

/-!
Completing a zero-sum-free set to a minimal zero sum gives a sharper budget for
a nonempty prefix. The completion element may repeat one of the given terms.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Support

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}

/-- Only the full set attains the total sum. -/
theorem full_of_sum_eq (ha : IsZeroSumFree A) {T : Finset G} (ht : T ⊆ A)
    (he : ∑ x ∈ T, id x = ∑ x ∈ A, id x) : T = A := by
  have hz : ∑ x ∈ A \ T, id x = 0 := by
    have h := sum_sdiff ht (f := id)
    rw [he] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  have hn : A \ T = ∅ := by
    by_contra h
    exact ha _ sdiff_subset (nonempty_iff_ne_empty.mpr h) hz
  exact Subset.antisymm ht (sdiff_eq_empty_iff_subset.mp hn)

/-- A zero sum meeting the completion position exhausts the prefix. -/
theorem exhaust_prefix (ha : IsZeroSumFree A) (hb : B ⊆ A)
    {S T : Finset G} (hs : S ⊆ B) (ht : T ⊆ insert (-(∑ x ∈ A, id x)) (A \ B))
    (hz : (∑ x ∈ S, id x) + (∑ x ∈ T, id x) = 0) :
    (-(∑ x ∈ A, id x) ∈ T → S = B) ∧
    (-(∑ x ∈ A, id x) ∉ T → S = ∅ ∧ T = ∅) := by
  let a := -(∑ x ∈ A, id x)
  have aux {U : Finset G} (hu : U ⊆ A \ B) :
      S ∪ U ⊆ A ∧ Disjoint S U := by
    exact ⟨union_subset (hs.trans hb) (hu.trans sdiff_subset),
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hu hy)).2 (hs hx)⟩
  constructor
  · intro h
    have hu : T.erase a ⊆ A \ B := fun _ hx =>
      (mem_insert.mp (ht (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
    obtain ⟨hi,hd⟩ := aux hu
    have he : S ∪ T.erase a = A := by
      apply full_of_sum_eq ha hi
      rw [sum_union hd]
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg, add_assoc]
      change (∑ x ∈ S, id x) + ((∑ x ∈ T.erase a, id x) + id a) = 0
      rwa [sum_erase_add _ _ h]
    refine Subset.antisymm hs ?_
    intro x hx
    have hx' : x ∈ S ∪ T.erase a := he.symm ▸ hb hx
    exact (mem_union.mp hx').resolve_right (fun hy => (mem_sdiff.mp (hu hy)).2 hx)
  · intro h
    have hu : T ⊆ A \ B := fun _ hx =>
      (mem_insert.mp (ht hx)).resolve_left (fun e => h (e ▸ hx))
    obtain ⟨hi,hd⟩ := aux hu
    have he : S ∪ T = ∅ := by
      by_contra hn
      apply ha _ hi (nonempty_iff_ne_empty.mpr hn)
      rw [sum_union hd]
      exact hz
    simpa using he

/-- The complemented suffix is free even when the inserted element already occurs. -/
theorem augmented_free (ha : IsZeroSumFree A) (hb : B ⊆ A) (hn : B.Nonempty) :
    IsZeroSumFree (insert (-(∑ x ∈ A, id x)) (A \ B)) := by
  intro T ht hne hz
  have h := exhaust_prefix ha hb (empty_subset _) ht (by rw [sum_empty,zero_add]; exact hz)
  by_cases q : -(∑ x ∈ A, id x) ∈ T
  · exact hn.ne_empty (h.1 q).symm
  · exact hne.ne_empty (h.2 q).2

/-- The two supports spend at most two points in common after reflection. -/
theorem prefix_augmented_card [Fintype G] (ha : IsZeroSumFree A) (hb : B ⊆ A) :
    (sums B id).card + (sums (insert (-(∑ x ∈ A, id x)) (A \ B)) id).card ≤
      Fintype.card G + 2 := by
  let X := sums B id
  let Y := sums (insert (-(∑ x ∈ A, id x)) (A \ B)) id
  have hi : X ∩ Y.image Neg.neg ⊆ {0, ∑ x ∈ B, id x} := by
    intro x hx
    obtain ⟨hs,ht⟩ := mem_inter.mp hx
    obtain ⟨S,hS,rfl⟩ := mem_sums.mp hs
    obtain ⟨y,hy,he⟩ := mem_image.mp ht
    obtain ⟨T,hT,rfl⟩ := mem_sums.mp hy
    have h := exhaust_prefix ha hb hS hT (by rw [← he,neg_add_cancel])
    by_cases q : -(∑ x ∈ A, id x) ∈ T
    · simp [h.1 q]
    · simp [(h.2 q).1]
  have hc := card_union_add_card_inter X (Y.image Neg.neg)
  rw [card_image_of_injective _ neg_injective] at hc
  change X.card + Y.card ≤ _
  rw [← hc]
  exact Nat.add_le_add (card_le_univ _) ((card_le_card hi).trans
    ((card_insert_le _ _).trans (by simp)))

/-- A support lower bound for the augmented size limits every signed prefix,
unless the completion element still lies outside that prefix in the given set. -/
theorem prune_augmented [Fintype G] (ha : IsZeroSumFree A) (hb : B ⊆ A)
    (hn : B.Nonempty) {R : Finset G} (hr : R ⊆ B) {L : ℕ}
    (hl : ∀ T : Finset G, T.card = A.card - B.card + 1 → IsZeroSumFree T →
      L < (sums T id).card) :
    (sums B (signed R id)).card + L ≤ Fintype.card G + 1 ∨
      -(∑ x ∈ A, id x) ∈ A \ B := by
  refine or_iff_not_imp_right.mpr ?_
  intro h
  rw [signed_card hr]
  have hq := hl _ (by rw [card_insert_of_notMem h,card_sdiff_of_subset hb])
    (augmented_free ha hb hn)
  have := prefix_augmented_card ha hb
  omega

#print axioms full_of_sum_eq
#print axioms exhaust_prefix
#print axioms augmented_free
#print axioms prefix_augmented_card
#print axioms prune_augmented

end Arxiv.«2612.03591».Support
