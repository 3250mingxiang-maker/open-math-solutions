/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import HitShare

/-!
# Counting the subsets which meet a prescribed matching
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {α : Type*} [DecidableEq α] {A : Finset α} {p : α → α} {x y : α} {k : ℕ}

def total (A : Finset α) (k : ℕ) (p : α → α) (x : α) :=
  ∑ S ∈ A.powersetCard k, share p S x

theorem total_eq (ok : Pairs A p) (hx : x ∈ A) (hy : y ∈ A) (nx : p x ≠ x)
    (ny : p y ≠ y) : total A k p x = total A k p y := by
  obtain ⟨q,hq,rfl,comm⟩ := exchange ok hx hy nx ny
  let f (S : Finset α) (_ : S ∈ A.powersetCard k) := S.image q
  have mem (S : Finset α) (h : S ∈ A.powersetCard k) : f S h ∈ A.powersetCard k := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun _ u => hq.2 _ (sub u)),
      (card_image_of_injective _ hq.1.injective).trans card⟩
  have twice (S : Finset α) (h : S ∈ A.powersetCard k) : f (f S h) (mem S h) = S := by
    change (S.image q).image q = S
    rw [image_image,show q ∘ q = id from funext hq.1,image_id]
  unfold total
  apply sum_bij' f f mem mem twice twice
  intro S _
  exact (share_image hq.1.injective comm S x).symm

theorem total_bound (ok : Pairs A p) (full : (isolated A p).card ≤ 1)
    (hx : x ∈ A) (nx : p x ≠ x) (big : A.card+1 < 2*k) :
    (↑(A.powersetCard k).card : ℚ) ≤ A.card * total A k p x := by
  have point (y : α) (hy : y ∈ A) : total A k p y ≤ total A k p x := by
    by_cases ny : p y = y
    · have small : total A k p y = 0 := by
        apply sum_eq_zero
        intro S _
        simp [share,hit,ny]
      rw [small]
      exact sum_nonneg (fun _ _ => share_nonneg _ _ _)
    exact (total_eq ok hy hx ny nx).le
  have all := sum_le_sum point
  rw [sum_const,nsmul_eq_mul] at all
  apply le_trans _ all
  unfold total
  rw [sum_comm]
  have eq (S : Finset α) (h : S ∈ A.powersetCard k) : (∑ y ∈ A, share p S y) = 1 := by
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp h
    exact share_sum sub (hit_exists ok full sub (by omega))
  rw [sum_congr rfl eq]
  simp

theorem count_hitting (ok : Pairs A p) (big : A.card+1 < 2*k)
    {X : Finset α} (sub : X ⊆ A) (proper : ∀ x ∈ X, p x ≠ x)
    (F : Finset α → ℚ) (nn : ∀ S, 0 ≤ F S)
    (yes : ∀ S, ∀ x ∈ X, x ∈ S → p x ∈ S → 1 ≤ F S) :
    (X.card : ℚ) * (A.powersetCard k).card ≤
      A.card * ∑ S ∈ A.powersetCard k, F S := by
  obtain ⟨q,hq,same,full⟩ := complete ok
  have bound (x : α) (hx : x ∈ X) := total_bound hq full (sub hx)
    (by rw [same x (proper x hx)]; exact proper _ hx) big
  have h := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  refine le_trans h (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold total
  rw [sum_comm]
  apply sum_le_sum
  intro S hs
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

#print axioms total_eq
#print axioms total_bound
#print axioms count_hitting

end Arxiv.«2612.03591».Matchings
