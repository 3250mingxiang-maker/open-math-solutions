/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Exchange

/-!
# Sharing a unit among the vertices of fully occupied edges
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {α : Type*} [DecidableEq α] {A S : Finset α} {p : α → α}

def hit (p : α → α) (S : Finset α) := S.filter (fun x => p x ≠ x ∧ p x ∈ S)

def share (p : α → α) (S : Finset α) (x : α) : ℚ :=
  if x ∈ hit p S then (↑(hit p S).card : ℚ)⁻¹ else 0

theorem hit_exists (ok : Pairs A p) (full : (isolated A p).card ≤ 1)
    (sub : S ⊆ A) (big : A.card+1 < 2*S.card) : (hit p S).Nonempty := by
  by_contra empty
  have cover : S ∪ S.image p ⊆ A :=
    union_subset sub (image_subset_iff.mpr (fun _ h => ok.2 _ (sub h)))
  have overlap : S ∩ S.image p ⊆ isolated A p := by
    intro x hx
    obtain ⟨hs,hi⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    refine mem_filter.mpr ⟨sub hs,?_⟩
    by_contra neq
    exact empty ⟨_,mem_filter.mpr ⟨hs,neq,by rwa [ok.1]⟩⟩
  have h := card_union_add_card_inter S (S.image p)
  rw [card_image_of_injective _ ok.1.injective] at h
  have := card_le_card cover
  have := card_le_card overlap
  omega

theorem share_nonneg (p : α → α) (S : Finset α) (x : α) : 0 ≤ share p S x := by
  unfold share
  split <;> positivity

theorem share_sum (sub : S ⊆ A) (hn : (hit p S).Nonempty) :
    ∑ x ∈ A, share p S x = 1 := by
  have inc : hit p S ⊆ A := (filter_subset _ _).trans sub
  have nn : (↑(hit p S).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  unfold share
  rw [← sum_filter,show A.filter (fun x => x ∈ hit p S) = hit p S by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun h => inc h))]
  rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ nn]

theorem share_image {q : α → α} (inj : Function.Injective q)
    (comm : ∀ z, q (p z) = p (q z)) (S : Finset α) (x : α) :
    share p (S.image q) (q x) = share p S x := by
  have mem {T : Finset α} {a : α} : q a ∈ T.image q ↔ a ∈ T := by
    rw [mem_image]
    simp only [inj.eq_iff,exists_eq_right]
  have same : hit p (S.image q) = (hit p S).image q := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨hz,hne,hp⟩ := mem_filter.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      rw [← comm] at hp hne
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,fun e => hne (congrArg q e),
        mem.mp hp⟩)
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨h,n,d⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem _ h,by rw [← comm]; exact inj.ne n,
        by rw [← comm]; exact mem_image_of_mem _ d⟩
  simp only [share,same,mem,card_image_of_injective _ inj]

#print axioms hit_exists
#print axioms share_nonneg
#print axioms share_sum
#print axioms share_image

end Arxiv.«2612.03591».Matchings
