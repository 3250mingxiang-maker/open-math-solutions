/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import StrictHits
public import MissingPartner
public import PairSelection

/-!
# Selecting a subset with at least the original size in pair sums
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S : Finset G} {k : ℕ}

theorem more_colour (A : Finset G) (z : G) (hz : z ∈ colours A) (miss : ∃ y ∈ A, y ∉ ends A z)
    (fit : k ≤ A.card) (four : 4 ≤ k) (big : A.card+1 < 2*k) :
    ((ends A z).card : ℚ)*(A.powersetCard k).card <
      A.card*(∑ S ∈ A.powersetCard k, if z ∈ colours S then (1 : ℚ) else 0) := by
  have ne (x : G) (h : x ∈ ends A z) : partner A z x ≠ x := by
    rw [partner,ite_eq_left h]
    exact (mem_erase.mp (mem_filter.mp h).2).1
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_colours.mp hz
  have good : (ends A (x+y)).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,by simpa using hy⟩⟩
  apply count_more (partner_pairs A (x+y)) big fit four (filter_subset _ _) ne good miss
    (fun S => if (x+y) ∈ colours S then 1 else 0) (by intro; split <;> norm_num)
  intro S w hw hs hp
  change w ∈ ends A (x+y) at hw
  have inside : (x+y) ∈ colours S := by
    refine mem_colours.mpr ⟨_,hs,_,mem_erase.mpr ⟨ne _ hw,hp⟩,?_⟩
    rw [partner,ite_eq_left hw]
    abel
  simp [inside]

theorem rich_pair_select (varied : Varied A) (four : 4 ≤ k) (fit : k ≤ A.card) (big : A.card+1 < 2*k) :
    ∃ S ⊆ A, S.card = k ∧ A.card ≤ (colours S).card := by
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq fit
  have ne : (A.powersetCard k).Nonempty := ⟨T,mem_powersetCard.mpr ⟨sub,ct⟩⟩
  obtain ⟨S,hs,most⟩ := exists_max_image (A.powersetCard k) (fun S => (colours S).card) ne
  refine ⟨S,(mem_powersetCard.mp hs).1,(mem_powersetCard.mp hs).2,?_⟩
  obtain ⟨z,hz,miss⟩ := imperfect (by omega) varied
  have h := sum_lt_sum (s := colours A) (fun w _ => count_colour A w big)
    ⟨z,hz,more_colour A z hz miss fit four big⟩
  rw [← sum_mul,← mul_sum,sum_comm] at h
  have h' : (∑ z ∈ colours A, ((ends A z).card : ℚ)) =
      (A.card : ℚ)*((A.card-1 : ℕ) : ℚ) := by exact_mod_cast endpoints A
  rw [h'] at h
  have bound (U : Finset G) (hu : U ∈ A.powersetCard k) :
      (∑ z ∈ colours A, if z ∈ colours U then (1 : ℚ) else 0) ≤ (colours S).card := by
    rw [inner_sum (mem_powersetCard.mp hu).1]
    exact_mod_cast most U hu
  have total' := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at total'
  have small : (0 : ℚ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have pos : (0 : ℚ) < (A.powersetCard k).card := by exact_mod_cast card_pos.mpr ne
  rw [mul_assoc] at h
  have price := (lt_of_mul_lt_mul_left h small.le).trans_le total'
  rw [mul_comm _ (↑(A.powersetCard k).card : ℚ)] at price
  have sharp : A.card-1 < (colours S).card := by
    exact_mod_cast lt_of_mul_lt_mul_left price pos.le
  omega

#print axioms more_colour
#print axioms rich_pair_select

end Arxiv.«2612.03591».Matchings
