/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mixed_inputs

/-!
# Kourovka 20.12. Exact matching of both halves at equality
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem MixedRows.single_target (d : MixedRows x y u C) :
    (singles {1,y⁻¹} {1,x,y} C).image (u*·) ⊆ mixedContacts x y u C := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  have h := mem_singles.mp hp
  have eq : ({1,y,x} : Finset G) = {1,x,y} := by ext t;simp [or_comm]
  have k := d.swap.cross (p := p) (by rwa [eq])
  rw [eq,inv_inv,mul_assoc] at k
  refine mem_inter.mpr ⟨k,?_⟩
  have hmem := h.mem
  rw [mul_assoc] at hmem
  obtain ⟨i,hi,t,ht,rfl⟩ := mem_mul.mp hmem
  change u*(i*t) ∈ ({u,u*y⁻¹} : Finset G)*(({1,x,y} : Finset G)*C)
  rw [← mul_assoc u i t]
  have row : u*i ∈ ({u,u*y⁻¹} : Finset G) := by
    rcases mem_insert.mp hi with e|e
    · simp [e]
    simp [mem_singleton.mp e]
  exact mul_mem_mul row ht

theorem MixedRows.ten (d : MixedRows x y u C) (size : #C = 5)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) :
    #(mixedContacts x y u C) < #(mixedInputs x y u C) ∧ #(mixedInputs x y u C) ≤ 11 :=
  ⟨d.inputs.bound pr (MixedRows.parts x y u) d.disjoint (d.last.mono d.anchors),
   (Nat.le_add_right _ _).trans (d.eleven size)⟩

theorem MixedRows.tight (d : MixedRows x y u C) (size : #C = 5)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (sub : D ⊆ mixedContacts x y u C) (full : 10 ≤ #D) :
    D = mixedContacts x y u C ∧ #D = 10 ∧ #(mixedInputs x y u C) = 11 ∧
    #(suffixProducts x y u C) = 4 ∧ Disjoint (doubleEnds x y C) (otherEnds x y C) ∧
    ∀ h : G, #(mixedInputs x y u C ∩ band (mixedInputs x y u C) h) ≤ #(D ∩ band D h) + 1 := by
  obtain ⟨a,b⟩ := d.ten size pr
  have c := card_le_card sub
  have p := d.input_cost
  have q := d.suffix_lower
  rw [size] at p q
  exact ⟨eq_of_subset_of_card_le sub (by omega),by omega,by omega,by omega,
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),
    (d.inputs.subset sub).tight_shift pr (MixedRows.parts x y u) d.disjoint (by omega)⟩

theorem MixedRows.twenty_equal (d : MixedRows x y u C) (size : #C = 5)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (full : 20 ≤ totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C) :
    singles {1,x⁻¹} {1,x,y} C = mixedContacts x y u C ∧
    singles {1,x⁻¹} {1,x,y} C = (singles {1,y⁻¹} {1,x,y} C).image (u*·) ∧
    #(singles {1,x⁻¹} {1,x,y} C) = 10 := by
  have l : singles {1,x⁻¹} {1,x,y} C ⊆ mixedContacts x y u C :=
    fun _ k => (mem_singles.mp k).both d.bad (MixedRows.parts x y u)
  have el := card_le_card l
  have er := card_le_card d.single_target
  have cnt : #((singles {1,y⁻¹} {1,x,y} C).image (u*·)) =
      #(singles {1,y⁻¹} {1,x,y} C) :=
    card_image_of_injective _ (fun _ _ => mul_left_cancel)
  obtain ⟨a,b⟩ := d.ten size pr
  unfold totalSingles at full
  have e := d.tight size pr l (by omega)
  have g := d.tight size pr d.single_target (by omega)
  exact ⟨e.1,e.1.trans g.1.symm,e.2.1⟩

#print axioms MixedRows.single_target
#print axioms MixedRows.ten
#print axioms MixedRows.tight
#print axioms MixedRows.twenty_equal

end Kourovka.«20.12»
