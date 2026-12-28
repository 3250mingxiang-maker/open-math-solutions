/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import grid_exact

/-!
# Kourovka 20.12. An additional endpoint for every coset meeting the interior
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

variable {J : Subgroup G}

/-- Every occupied right coset contributes one boundary term. A coset
meeting the prescribed interior contributes one more. -/
theorem interior_charge (h2 : HasUniqueNProd 2 G) (ne : u ≠ 1) (hu : u ∈ J)
    (sub : S ⊆ D) (step : ∀ p ∈ S, u⁻¹*p ∈ D ∧ u*p ∈ D) :
    #S + #(sites J D) + #(sites J S) ≤ #D := by
  let E := returns u D
  have l : S ⊆ E := fun p hp => mem_returns.mpr ⟨sub hp,(step p hp).2⟩
  have m : S ⊆ returns u⁻¹ E := by
    intro p hp
    exact mem_returns.mpr ⟨l hp,mem_returns.mpr
      ⟨(step p hp).1,by rw [mul_inv_cancel_left];exact sub hp⟩⟩
  have a := sites_return_bound h2 ne hu D
  change #(sites J D) ≤ #D - #E at a
  have b := sites_return_bound h2 (inv_ne_one.mpr ne) (J.inv_mem hu) E
  have c := card_le_card (sites_mono J l)
  have f := card_le_card m
  have g : #E ≤ #D := returns_le u D
  have h := returns_le u⁻¹ E
  omega

theorem interior_exceptions (h2 : HasUniqueNProd 2 G) (ne : u ≠ 1) (hu : u ∈ J)
    (sub : S ⊆ D) (step : ∀ p ∈ S, u⁻¹*p ∈ D ∧ u*p ∈ D) (off : D ⊆ S ∪ P) :
    #(sites J D) + #(sites J S) ≤ #P := by
  have c := interior_charge h2 ne hu sub step
  have k := (card_le_card off).trans (card_union_le _ _)
  omega

theorem interior_singles (d : TwoLayers x y u C) (hu : u ∈ J) :
    #(sites J (fiveGrid x y*C)) + #(sites J (singles {1,x⁻¹} {1,x,y} C)) ≤
    shortfall {1,x⁻¹} {1,x,y} C := by
  rw [← five_grid,shortfall]
  have e := interior_charge d.up d.une hu (singles_sub (L := {1,x⁻¹}) (B := {1,x,y}) (C := C))
    (fun _ hp => (mem_singles.mp hp).neighbors d.split)
  omega

#print axioms interior_charge
#print axioms interior_exceptions
#print axioms interior_singles

end Kourovka.«20.12»
