/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import InternalSums
public import RichPairs

/-!
# Restricted sums when doubles vary, in particular for odd order
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S : Finset G} {k : ℕ}

theorem strong_lower_half (varied : Varied A) (one : 1 ≤ k) (small : 2*k ≤ A.card) :
    A.card ≤ (picks A k).card := by
  by_cases single : k = 1
  · subst k
    apply card_le_card
    intro x hx
    exact mem_image.mpr ⟨{x},mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx,by simp⟩,by simp⟩
  obtain ⟨S,sub,size,rich⟩ := rich_pair_select (A := A) (k := A.card+2-k)
    varied (by omega) (by omega) (by omega)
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

theorem internal_sums_strong (varied : Varied A) (one : 1 ≤ k) (proper : k < A.card) :
    A.card ≤ (picks A k).card := by
  by_cases small : 2*k ≤ A.card
  · exact strong_lower_half varied one small
  apply (strong_lower_half (A := A) (k := A.card-k) varied (by omega) (by omega)).trans
  apply card_le_card_of_injOn (fun z => (∑ i ∈ A, i)-z) _ (fun _ _ _ _ h => by simpa using h)
  intro z hz
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨sub,ct⟩ := mem_powersetCard.mp hs
  refine mem_image.mpr ⟨A \ S,mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,
    eq_sub_of_add_eq (sum_sdiff sub)⟩
  rw [card_sdiff_of_subset sub]
  omega

theorem internal_sums_odd [Finite G] (odd : Odd (Nat.card G))
    (one : 1 ≤ k) (proper : k < A.card) : A.card ≤ (picks A k).card := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  apply internal_sums_strong _ one proper
  refine ⟨_,ha,_,hb,?_⟩
  intro eq
  have h₂ : (2:ℕ) • (a-b) = 0 := by rw [smul_sub,two_nsmul,two_nsmul,eq,sub_self]
  have ho := Nat.eq_one_of_dvd_coprimes odd.coprime_two_left
    (addOrderOf_dvd_of_nsmul_eq_zero h₂) (addOrderOf_dvd_natCard _)
  have hz : (1:ℕ) • (a-b) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
  rw [one_smul] at hz
  exact ne (sub_eq_zero.mp hz)

#print axioms strong_lower_half
#print axioms internal_sums_strong
#print axioms internal_sums_odd

end Arxiv.«2612.03591».Matchings
