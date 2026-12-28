/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MeanShare

/-!
# Strict averaging when a nearly perfect matching has an isolated point
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {α : Type*} [DecidableEq α] {A S X : Finset α} {p : α → α} {x y : α} {k : ℕ}

theorem positive_share (hx : x ∈ hit p S) : 0 < share p S x := by
  rw [share,ite_eq_left hx]
  have h := card_pos.mpr (show (hit p S).Nonempty from ⟨_,hx⟩)
  positivity

theorem isolate_strict (ok : Pairs A p) (full : (isolated A p).card ≤ 1)
    (hx : x ∈ A) (nx : p x ≠ x) (hy : y ∈ A) (ny : p y = y)
    (fit : k ≤ A.card) (big : A.card+1 < 2*k) :
    (↑(A.powersetCard k).card : ℚ) < A.card * total A k p x := by
  obtain ⟨S,part,n⟩ := exists_subset_card_eq fit
  have ne : (A.powersetCard k).Nonempty :=
    ⟨S,mem_powersetCard.mpr ⟨part,n⟩⟩
  have pos : 0 < total A k p x := by
    have h := total_bound ok full hx nx big
    have t : (0 : ℚ) < (A.powersetCard k).card := by exact_mod_cast card_pos.mpr ne
    by_contra! bad
    exact (t.trans_le h).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad)
  have zero (z : α) (fix : p z = z) : total A k p z = 0 := by
    apply sum_eq_zero
    intro T _
    simp [share,hit,fix]
  have point (z : α) (hz : z ∈ A) : total A k p z ≤ total A k p x := by
    by_cases nz : p z = z
    · rw [zero z nz]
      exact pos.le
    exact (total_eq ok hz hx nz nx).le
  have high := sum_lt_sum point ⟨y,hy,by rw [zero y ny]; exact pos⟩
  rw [sum_const,nsmul_eq_mul] at high
  refine lt_of_le_of_lt ?_ high
  unfold total
  rw [sum_comm]
  have eq (T : Finset α) (h : T ∈ A.powersetCard k) : (∑ z ∈ A, share p T z) = 1 := by
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp h
    exact share_sum sub (hit_exists ok full sub (by omega))
  rw [sum_congr rfl eq]
  simp

theorem subset_share_strict (sub : X ⊆ A) (part : S ⊆ A)
    (miss : y ∉ X) (hy : y ∈ hit p S) :
    ∑ x ∈ X, share p S x < 1 := by
  have h := sum_le_sum_of_subset_of_nonneg
    (insert_subset ((filter_subset _ S).trans part hy) sub)
    (fun z _ _ => share_nonneg p S z)
  rw [sum_insert miss,share_sum part (show (hit p S).Nonempty from ⟨_,hy⟩)] at h
  exact (lt_add_of_pos_left _ (positive_share hy)).trans_le h

#print axioms positive_share
#print axioms isolate_strict
#print axioms subset_share_strict

end Arxiv.«2612.03591».Matchings
