/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Guard

/-!
# When a half-size free set has full support
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} {x y : G}

theorem one_or_none (hx : x ∈ insert 0 A) :
    ∃ S ⊆ A, S.card ≤ 1 ∧ (∑ i ∈ S, i) = x ∧ ∀ i ∈ S, i = x := by
  rcases mem_insert.mp hx with rfl|ha
  · exact ⟨∅,empty_subset _,by simp⟩
  exact ⟨{x},singleton_subset_iff.mpr ha,by simp⟩

theorem only_coincidence (ha : IsZeroSumFree A) (big : 3 ≤ A.card)
    (hx : x ∈ insert 0 A) (hy : y ∈ insert 0 A)
    (eq : x+y = ∑ i ∈ A, i) : x = y := by
  by_contra ne
  obtain ⟨S,hs,cs,es,ms⟩ := one_or_none hx
  obtain ⟨T,ht,ct,et,mt⟩ := one_or_none hy
  have dis : Disjoint S T := disjoint_left.mpr fun i hi hj =>
    ne ((ms i hi).symm.trans (mt i hj))
  have hu : S ∪ T ⊆ A := union_subset hs ht
  have he : (A \ (S ∪ T)).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset hu,card_union_of_disjoint dis]
    omega
  have h := sum_sdiff (f := id) hu
  simp only [id_eq] at h
  rw [sum_union dis,es,et,eq] at h
  exact ha _ sdiff_subset he (add_right_cancel (h.trans (zero_add _).symm))

theorem odd_lower [Finite G] (ha : IsZeroSumFree A) (big : 3 ≤ A.card)
    (odd : Odd (Nat.card G)) : 2*A.card+1 ≤ (sums A id).card := by
  let X := insert 0 A
  let b := ∑ i ∈ A, i
  let Y := X.image (fun x => b-x)
  have hy : X ∪ Y ⊆ sums A id := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨S,hs,_,e,_⟩ := one_or_none h
      exact mem_sums.mpr ⟨S,hs,e⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨S,hs,_,e,_⟩ := one_or_none hy
    refine mem_sums.mpr ⟨A \ S,sdiff_subset,?_⟩
    exact eq_sub_iff_add_eq.mpr (by rw [← e]; exact sum_sdiff hs)
  have twice (z : G) (hz : z ∈ X ∩ Y) : (2:ℕ) • z = b := by
    obtain ⟨h,h'⟩ := mem_inter.mp hz
    obtain ⟨w,hw,e⟩ := mem_image.mp h'
    have he : z+w = b := eq_sub_iff_add_eq.mp e.symm
    rw [← only_coincidence ha big h hw he] at he
    rw [two_nsmul]
    exact he
  have hc : (X ∩ Y).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have t : (2:ℕ) • (x-y) = 0 := by rw [smul_sub,twice x hx,twice y hy,sub_self]
    have ho := Nat.eq_one_of_dvd_coprimes odd.coprime_two_left
      (addOrderOf_dvd_of_nsmul_eq_zero t) (addOrderOf_dvd_natCard (x-y))
    have hz : (1:ℕ) • (x-y) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
    simpa only [one_smul,sub_eq_zero] using hz
  have hs : X.card = A.card+1 :=
    card_insert_of_notMem (fun h => not_isZeroSumFree_of_zero_mem h ha)
  have he : Y.card = X.card := card_image_of_injective _ sub_right_injective
  have := card_inter_add_card_union X Y
  have := card_le_card hy
  omega

theorem even_lower [Fintype G] (ha : IsZeroSumFree A) (size : 2*A.card = Fintype.card G) :
    Fintype.card G ≤ (sums A id).card := by
  have hn : (involutions A).Nonempty := by
    apply card_pos.mp
    have := count_directions ha
    have := card_le_univ (directions A)
    omega
  obtain ⟨x,hx⟩ := hn
  obtain ⟨mem,inv⟩ := mem_filter.mp hx
  have hi : ∀ y ∈ ({x} : Finset G), y = -y := by simpa
  have bound := protected_bound ha (singleton_subset_iff.mpr mem) hi
  rw [card_singleton,pow_one] at bound
  have := card_pos.mpr (show A.Nonempty from ⟨x,mem⟩)
  omega

theorem full_support [Fintype G] (ha : IsZeroSumFree A) (sat : Fintype.card G/2 = A.card)
    (good : Even (Fintype.card G) ∨ 3 ≤ A.card) : Fintype.card G ≤ (sums A id).card := by
  rcases good with ⟨k,e⟩|big
  · exact even_lower ha (by omega)
  rcases Nat.even_or_odd (Fintype.card G) with ⟨k,e⟩|odd
  · exact even_lower ha (by omega)
  have hi := odd_lower ha big (by rwa [Nat.card_eq_fintype_card])
  omega

#print axioms one_or_none
#print axioms only_coincidence
#print axioms odd_lower
#print axioms even_lower
#print axioms full_support

end Arxiv.«2612.03591».Threshold
