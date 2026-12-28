/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PairPalette

/-!
# Keeping almost as many pair sums as there were elements
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S : Finset G} {k : ℕ}

theorem colours_mono (part : S ⊆ A) : colours S ⊆ colours A := by
  intro z hz
  obtain ⟨x,hx,y,hy,h⟩ := mem_colours.mp hz
  exact mem_colours.mpr ⟨x,part hx,y,erase_subset_erase x part hy,h⟩

theorem inner_sum (part : S ⊆ A) :
    (∑ z ∈ colours A, if z ∈ colours S then (1 : ℚ) else 0) = (colours S).card := by
  rw [← sum_filter,show (colours A).filter (fun z => z ∈ colours S) = colours S by
    ext z
    exact mem_filter.trans (and_iff_right_of_imp (fun h => colours_mono part h))]
  simp

theorem pair_select (fit : k ≤ A.card) (big : A.card+1 < 2*k) :
    ∃ S ⊆ A, S.card = k ∧ A.card-1 ≤ (colours S).card := by
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq fit
  have ne : (A.powersetCard k).Nonempty := ⟨T,mem_powersetCard.mpr ⟨sub,ct⟩⟩
  obtain ⟨S,hs,most⟩ := exists_max_image (A.powersetCard k) (fun S => (colours S).card) ne
  refine ⟨S,(mem_powersetCard.mp hs).1,(mem_powersetCard.mp hs).2,?_⟩
  have h := sum_le_sum (s := colours A) (fun z _ => count_colour A z big)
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
  have price := (le_of_mul_le_mul_left h small).trans total'
  rw [mul_comm _ (↑(A.powersetCard k).card : ℚ)] at price
  exact_mod_cast le_of_mul_le_mul_left price pos

#print axioms colours_mono
#print axioms inner_sum
#print axioms pair_select

end Arxiv.«2612.03591».Matchings
