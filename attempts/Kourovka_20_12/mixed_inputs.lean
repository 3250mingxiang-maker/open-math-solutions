/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import cyclic_sample

/-!
# Kourovka 20.12. All contacts in the mixed rows use at most eleven suffixes
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- Throw away every suffix that is unique at the two designated rows. -/
noncomputable def mixedInputs (x y u : G) (C : Finset G) : Finset G :=
  (({1,x,y} : Finset G) * C) \ tiedEnds x y u C

theorem tied_subset (x y u : G) (C : Finset G) :
    tiedEnds x y u C ⊆ ({1,x,y} : Finset G)*C :=
  fun _ k => double_sub (mem_tied.mp k).1

theorem MixedRows.anchors (d : MixedRows x y u C) :
    C ⊆ mixedInputs x y u C := by
  intro c hc
  have k : c ∈ (({1,x,y} : Finset G)*C) :=
    mem_mul.mpr ⟨1,by simp,c,hc,one_mul _⟩
  refine mem_sdiff.mpr ⟨k,fun h => ?_⟩
  have row : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 c :=
    ⟨by simp,k,(mem_tied.mp h).2.1⟩
  exact ((d.suffix_row row).2.2.1 hc).1 rfl

theorem MixedRows.inputs (d : MixedRows x y u C) :
    CommonOutputs {1,x⁻¹} {u,u*y⁻¹} (mixedInputs x y u C) (mixedContacts x y u C) := by
  let T := ({1,x,y} : Finset G)*C
  let W := tiedEnds x y u C
  let A := ({1,x⁻¹,u,u*y⁻¹} : Finset G)
  have a : Guarded A T W 1 := fun _ h => (mem_tied.mp h).2.1
  have b : Guarded A T W u := fun _ h => (mem_tied.mp h).2.2
  constructor
  · apply a.shrink (by simp) d.disjoint (MixedRows.parts x y u) (tied_subset x y u C)
    intro t ht i hi ne
    obtain ⟨a,ha,f⟩ := mem_image.mp (mem_inter.mp (mem_tied.mp ht).1).1
    have e := mem_singleton.mp ((mem_insert.mp hi).resolve_left ne)
    exact ⟨a,mem_mul.mpr ⟨1,by simp,a,ha,one_mul _⟩,by rw [e,← f];group⟩
  unfold mixedContacts
  dsimp only
  rw [inter_comm]
  apply b.shrink (by simp) d.disjoint.symm ((MixedRows.parts x y u).trans (union_comm _ _))
    (tied_subset x y u C)
  intro t ht i hi ne
  obtain ⟨a,ha,f⟩ := mem_image.mp (mem_inter.mp (mem_tied.mp ht).1).2
  have e := mem_singleton.mp ((mem_insert.mp hi).resolve_left ne)
  exact ⟨a,mem_mul.mpr ⟨1,by simp,a,ha,one_mul _⟩,by rw [e,← f];group⟩

theorem MixedRows.input_cost (d : MixedRows x y u C) :
    #(mixedInputs x y u C) + #(suffixProducts x y u C) +
      2 * #(doubleEnds x y C ∩ otherEnds x y C) ≤ 3*#C := by
  have a := d.tied_count
  have b := suffix_account x y C
  have c := card_le_card (tied_subset x y u C)
  unfold mixedInputs suffixProducts
  rw [card_sdiff_of_subset (tied_subset x y u C)]
  omega

theorem MixedRows.eleven (d : MixedRows x y u C) (size : #C = 5) :
    #(mixedInputs x y u C) + 2 * #(doubleEnds x y C ∩ otherEnds x y C) ≤ 11 := by
  have a := d.input_cost
  have b := d.suffix_lower
  rw [size] at a b
  omega

theorem MixedRows.left_inputs (d : MixedRows x y u C) :
    CommonOutputs {1,x⁻¹} {u,u*y⁻¹} (mixedInputs x y u C) (singles {1,x⁻¹} {1,x,y} C) :=
  d.inputs.subset (fun _ k => (mem_singles.mp k).both d.bad (MixedRows.parts x y u))

#print axioms tied_subset
#print axioms MixedRows.anchors
#print axioms MixedRows.inputs
#print axioms MixedRows.input_cost
#print axioms MixedRows.eleven
#print axioms MixedRows.left_inputs

end Kourovka.«20.12»
