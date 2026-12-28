/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import isolated_labels

/-!
# Kourovka 20.12. At four grouped outputs only the two marked suffixes can be ties
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem row_to_grouped (h : RowSuffix A B C a t) :
    (t⁻¹,a⁻¹) ∈ grouped C⁻¹ B⁻¹ A⁻¹ := by
  rw [mem_grouped,← mul_inv_rev]
  refine ⟨inv_mem_inv h.2.1,inv_mem_inv h.1,?_⟩
  intro p q hp hq e
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hp
  obtain ⟨c,hc,rfl⟩ := mem_inv.mp hq
  have r := h.2.2 hc hb (by apply inv_injective; rwa [mul_inv_rev,mul_inv_rev])
  rw [r.1,r.2]
  exact ⟨rfl,rfl⟩

theorem MixedRows.tie_limit (d : MixedRows x y u C) (size : #C ≤ 5)
    (mark : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹ p⁻¹ q⁻¹)
    (cnt : #(suffixProducts x y u C) ≤ 4) :
    tiedEnds x y u C ⊆ {p,q} := by
  intro a ha
  have k := mem_tied.mp ha
  have t := tied_subset x y u C ha
  have one := row_to_grouped
    (show RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 a from ⟨by simp,t,k.2.1⟩)
  have two := row_to_grouped
    (show RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C u a from ⟨by simp,t,k.2.2⟩)
  obtain ⟨h,hi,ui⟩ := mem_grouped.mp one
  obtain ⟨_,hj,uj⟩ := mem_grouped.mp two
  by_contra ne
  simp only [mem_insert,mem_singleton,not_or] at ne
  have e := mark.four_grouped d.up (fun k => d.bad (reverse_triple k))
    (by rwa [card_inv]) cnt h (inv_injective.ne ne.1) (inv_injective.ne ne.2) _ hi _ hj ui uj
  exact disjoint_left.mp d.disjoint (show 1 ∈ ({1,x⁻¹} : Finset G) by simp) (by
    rw [inv_injective e];simp)

def fourInputs (x y : G) : Finset G := {1,y⁻¹*x,y,x*y⁻¹*x}

theorem four_inputs_checked :
    #(fourInputs wx wy) = 4 ∧ ∀ a ∈ fourInputs wx wy, a ∈ stencil := by
  decide +kernel

theorem Directions.four_inputs (dir : Directions x y) (h2 : HasUniqueNProd 2 G) :
    #(fourInputs x y) = 4 := by
  obtain ⟨f,rfl,rfl,h⟩ := word_model h2 dir
  have e : fourInputs (f wx) (f wy) = (fourInputs wx wy).image f := by
    simp [fourInputs]
  rw [e,card_image_of_injOn]
  · exact four_inputs_checked.1
  exact fun _ ha _ hb => h (four_inputs_checked.2 _ ha) (four_inputs_checked.2 _ hb)

#print axioms row_to_grouped
#print axioms MixedRows.tie_limit
#print axioms four_inputs_checked
#print axioms Directions.four_inputs

end Kourovka.«20.12»
