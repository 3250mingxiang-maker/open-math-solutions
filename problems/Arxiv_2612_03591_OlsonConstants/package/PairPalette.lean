/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MeanShare

/-!
# Counting distinct pair sums in a large subset
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S : Finset G}
  {x y z : G} {k : ℕ}

def colours (A : Finset G) : Finset G :=
  A.biUnion (fun x => (A.erase x).image (x + ·))

def ends (A : Finset G) (z : G) : Finset G :=
  A.filter (fun x => z-x ∈ A.erase x)

def partner (A : Finset G) (z x : G) := if x ∈ ends A z then z-x else x

theorem mem_colours : z ∈ colours A ↔ ∃ x ∈ A, ∃ y ∈ A.erase x, x+y = z := by
  simp only [colours,mem_biUnion,mem_image]

theorem partner_pairs (A : Finset G) (z : G) : Pairs A (partner A z) := by
  have other {x : G} (h : x ∈ ends A z) : z-x ∈ ends A z := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨ne,inA⟩ := mem_erase.mp h'
    exact mem_filter.mpr ⟨inA,by rw [sub_sub_cancel]; exact mem_erase.mpr ⟨ne.symm,h⟩⟩
  constructor
  · intro x
    by_cases hx : x ∈ ends A z
    · rw [partner,partner,ite_eq_left hx,ite_eq_left (other hx),sub_sub_cancel]
    · simp [partner,hx]
  intro x hx
  unfold partner
  split
  case isTrue h => exact (mem_erase.mp (mem_filter.mp h).2).2
  exact hx

theorem count_colour (A : Finset G) (z : G) (big : A.card+1 < 2*k) :
    ((ends A z).card : ℚ)*(A.powersetCard k).card ≤
      A.card*(∑ S ∈ A.powersetCard k, if z ∈ colours S then (1 : ℚ) else 0) := by
  have ne (x : G) (h : x ∈ ends A z) : partner A z x ≠ x := by
    rw [partner,ite_eq_left h]
    exact (mem_erase.mp (mem_filter.mp h).2).1
  apply count_hitting (partner_pairs A z) big (filter_subset _ _) ne
    (fun S => if z ∈ colours S then 1 else 0) (by intro; split <;> norm_num)
  intro S x hx hs hp
  change x ∈ ends A z at hx
  have inside : z ∈ colours S := by
    refine mem_colours.mpr ⟨_,hs,_,mem_erase.mpr ⟨ne _ hx,hp⟩,?_⟩
    rw [partner,ite_eq_left hx]
    abel
  simp [inside]

theorem endpoints (A : Finset G) :
    ∑ z ∈ colours A, (ends A z).card = A.card*(A.card-1) := by
  have rows (z : G) : (ends A z).card =
      ∑ x ∈ A, if z-x ∈ A.erase x then (1 : ℕ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [rows]
  rw [sum_comm]
  have count (x : G) (hx : x ∈ A) :
      ∑ z ∈ colours A, (if z-x ∈ A.erase x then (1 : ℕ) else 0) = A.card-1 := by
    have eq : (colours A).filter (fun z => z-x ∈ A.erase x) = (A.erase x).image (x + ·) := by
      ext z
      rw [mem_filter,mem_image]
      constructor
      · exact fun h => ⟨_,h.2,by abel⟩
      rintro ⟨y,hy,rfl⟩
      exact ⟨mem_colours.mpr ⟨_,hx,_,hy,rfl⟩,by simpa using hy⟩
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq,
      card_image_of_injective _ (add_right_injective x),card_erase_of_mem hx,Nat.cast_id]
  rw [sum_congr rfl count,sum_const,nsmul_eq_mul,Nat.cast_id]

#print axioms mem_colours
#print axioms partner_pairs
#print axioms count_colour
#print axioms endpoints

end Arxiv.«2612.03591».Matchings
