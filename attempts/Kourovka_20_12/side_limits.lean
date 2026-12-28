/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import side_pairs

/-!
# Kourovka 20.12. Consequences of twelve suffixes for the two sizes and the two supplies
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

noncomputable def leftPairs (x y u : G) (C : Finset G) :=
  sidePairs {1,x⁻¹,u,u*y⁻¹} {1,x,y} C {1,x⁻¹}

noncomputable def rightPairs (x y u : G) (C : Finset G) :=
  sidePairs {1,x⁻¹,u,u*y⁻¹} {1,x,y} C {u,u*y⁻¹}

structure SideBound (l r p q i n : ℕ) : Prop where
  left : 2*l ≤ 24 + i + p
  right : 2*r ≤ 24 + i + q
  first : p ≤ 3
  second : q ≤ 3
  total : p + q = n
  lower : 4 ≤ n
  cap : i + n ≤ 13

theorem left_grid_eq (x y : G) (C : Finset G) :
    ({1,x⁻¹} : Finset G)*(({1,x,y} : Finset G)*C) = fiveGrid x y * C := by
  rw [← mul_assoc,five_grid]

theorem right_grid_eq (x y u : G) (C : Finset G) :
    ({u,u*y⁻¹} : Finset G)*(({1,x,y} : Finset G)*C) =
      (fiveGrid y x * C).image (u*·) := by
  have flip : ({1,x,y} : Finset G) = {1,y,x} := by ext; simp [or_comm]
  have e : ({u,u*y⁻¹} : Finset G) = {u} * ({1,y⁻¹} : Finset G) := by
    ext z
    simp only [mem_insert,mem_singleton,mem_mul]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨_,rfl,1,.inl rfl,mul_one _⟩
      exact ⟨_,rfl,_,.inr rfl,rfl⟩
    rintro ⟨_,rfl,t,(rfl|rfl),rfl⟩
    · exact .inl (mul_one _)
    exact .inr rfl
  rw [e,mul_assoc,flip,left_grid_eq]
  ext z
  rw [mem_mul,mem_image]
  simp only [mem_singleton,exists_eq_left]

theorem Twelve.side_cap (h : Twelve x y u C) {L : Finset G} (no : 1 ∉ L ∨ u ∉ L) :
    #(sidePairs {1,x⁻¹,u,u*y⁻¹} {1,x,y} C L) ≤ 3 := by
  have le : #(doubleEnds x y C ∪ otherEnds x y C) ≤ 3 :=
    (card_union_le _ _).trans h.three.le
  apply le_trans _ le
  apply side_transfer
  · intro a t k
    exact mem_union.mpr (h.mixed.suffix_row (mem_sidePairs.mp k).2).2.1
  intro a b t k l
  obtain ⟨ha,r⟩ := mem_sidePairs.mp k
  obtain ⟨hb,s⟩ := mem_sidePairs.mp l
  by_contra ne
  have g := (h.mixed.suffix_tie r s ne).2
  grind only

theorem Twelve.bounds (h : Twelve x y u C) :
    SideBound #(fiveGrid x y * C) #(fiveGrid y x * C)
      #(leftPairs x y u C) #(rightPairs x y u C) #(mixedContacts x y u C)
      #(suffixProducts x y u C) := by
  have d := h.mixed
  have parts := MixedRows.parts x y u
  have l := side_width parts ({1,x,y} : Finset G) C
  have r := side_width (parts.trans (union_comm _ _)) ({1,x,y} : Finset G) C
  have nl : #({1,x⁻¹} : Finset G) = 2 := by
    exact card_pair (inv_ne_one.mpr d.grid.xne).symm
  have nr : #({u,u*y⁻¹} : Finset G) = 2 := card_pair (fun e =>
    inv_ne_one.mpr d.grid.yne (mul_left_cancel (e.symm.trans (mul_one _).symm)))
  rw [nl,h.total] at l
  rw [nr,h.total,inter_comm] at r
  have b := d.suffix_lower
  rw [h.size] at b
  have k := d.input_cost
  rw [h.size] at k
  have f := d.two_spare h.privateBlock
  refine ⟨?_,?_,h.side_cap (.inr (disjoint_left.mp d.disjoint.symm (by simp))),
    h.side_cap (.inl (disjoint_left.mp d.disjoint (by simp))),
    side_pairs_total parts d.disjoint _ _,by omega,by omega⟩
  · rw [← left_grid_eq]
    exact l
  rw [← card_image_of_injective (fiveGrid y x*C) (show Function.Injective (u*·) from
    fun _ _ => mul_left_cancel),← right_grid_eq]
  exact r

theorem SideBound.large_right {a b p q i n : ℕ} (h : SideBound a b p q i n) (high : 18 ≤ b) :
    b = 18 ∧ p = 1 ∧ q = 3 ∧ i = 9 ∧ n = 4 ∧ a ≤ 17 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  omega

theorem SideBound.small {a b p q i n : ℕ} (h : SideBound a b p q i n) (l : 2 ≤ p) (r : 2 ≤ q) :
    a ≤ 17 ∧ b ≤ 17 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  omega

#print axioms left_grid_eq
#print axioms right_grid_eq
#print axioms Twelve.side_cap
#print axioms Twelve.bounds
#print axioms SideBound.large_right
#print axioms SideBound.small

end Kourovka.«20.12»
