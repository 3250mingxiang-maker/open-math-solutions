/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import IsolatedShare

/-!
# Strict counting for nonempty matchings missing a vertex
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {α : Type*} [DecidableEq α] {A S X : Finset α} {p : α → α} {x y : α} {k : ℕ}

theorem count_more (ok : Pairs A p) (big : A.card+1 < 2*k)
    (fit : k ≤ A.card) (four : 4 ≤ k)
    (sub : X ⊆ A) (proper : ∀ x ∈ X, p x ≠ x)
    (ne : X.Nonempty) (miss : ∃ y ∈ A, y ∉ X)
    (F : Finset α → ℚ) (nn : ∀ S, 0 ≤ F S)
    (yes : ∀ S, ∀ x ∈ X, x ∈ S → p x ∈ S → 1 ≤ F S) :
    (X.card : ℚ) * (A.powersetCard k).card <
      A.card * ∑ S ∈ A.powersetCard k, F S := by
  obtain ⟨q,hq,same,full⟩ := complete ok
  have bound (x : α) (hx : x ∈ X) := total_bound hq full (sub hx)
    (by rw [same x (proper x hx)]; exact proper _ hx) big
  have point (S : Finset α) (hs : S ∈ A.powersetCard k) : (∑ z ∈ X, share q S z) ≤ F S := by
    obtain ⟨part,ct⟩ := mem_powersetCard.mp hs
    by_cases pos : ∃ x ∈ X, x ∈ S ∧ q x ∈ S
    · obtain ⟨x,hx,hs,hq'⟩ := pos
      have t := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => share_nonneg q S y)
      rw [share_sum part (hit_exists hq full part (by omega))] at t
      exact t.trans (yes S x hx hs (by rwa [same x (proper x hx)] at hq'))
    have zero : ∑ x ∈ X, share q S x = 0 := by
      apply sum_eq_zero
      intro x hx
      have bad : x ∉ hit q S := fun h => pos ⟨x,hx,(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
      simp [share,bad]
    rw [zero]
    exact nn S
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,ny⟩ := miss
  have nx : q x ≠ x := by rw [same _ (proper _ hx)]; exact proper _ hx
  by_cases fy : q y = y
  · have h := sum_lt_sum bound ⟨_,hx,isolate_strict hq full (sub hx) nx hy fy fit big⟩
    rw [sum_const,nsmul_eq_mul,← mul_sum] at h
    refine h.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold total
    rw [sum_comm]
    exact sum_le_sum point
  have h := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have pA : (0 : ℚ) < A.card := by exact_mod_cast card_pos.mpr ⟨y,hy⟩
  refine lt_of_le_of_lt h (mul_lt_mul_of_pos_left ?_ pA)
  unfold total
  rw [sum_comm]
  let U : Finset α := {x,q x,y,q y}
  have su : U ⊆ A := by
    exact insert_subset (sub hx) (insert_subset (hq.2 x (sub hx))
      (insert_subset hy (singleton_subset_iff.mpr (hq.2 y hy))))
  have cu : U.card ≤ k := by
    have a := card_insert_le x ({q x,y,q y} : Finset α)
    have b := card_insert_le (q x) ({y,q y} : Finset α)
    have c := card_insert_le y ({q y} : Finset α)
    rw [card_singleton] at c
    unfold U
    omega
  obtain ⟨T,uT,tA,n⟩ := exists_subsuperset_card_eq su cu fit
  refine sum_lt_sum point ⟨T,mem_powersetCard.mpr ⟨tA,n⟩,?_⟩
  have hY : y ∈ hit q T := mem_filter.mpr ⟨uT (by simp [U]),fy,uT (by simp [U])⟩
  refine (subset_share_strict sub tA ny hY).trans_le
    (yes T x hx (uT (by simp [U])) ?_)
  rw [← same _ (proper _ hx)]
  exact uT (by simp [U])

#print axioms count_more

end Arxiv.«2612.03591».Matchings
