/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import marked_cost
public import axis85
public import mixedstrip

/-!
# Kourovka 20.12. Two units of slack in the mixed contact estimate
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem MixedRows.keeps (d : MixedRows x y u C) :
    KeepsSingles {1,x,y} C (mixedInputs x y u C) := by
  refine ⟨sdiff_subset,?_⟩
  intro b hb c hc k
  refine mem_sdiff.mpr ⟨mul_mem_mul hb hc,fun p => ?_⟩
  obtain ⟨l,r⟩ := mem_inter.mp (mem_tied.mp p).1
  obtain ⟨s,hs,e⟩ := mem_image.mp l
  obtain ⟨t,ht,f⟩ := mem_image.mp r
  exact (three_distinct d.size rfl).2.2
    ((k (by simp) hs e).1.trans (k (by simp) ht f).1.symm)

theorem MixedRows.pad_contacts (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (ne : V.Nonempty) (out : CommonOutputs {1,x⁻¹} {u,u*y⁻¹} (mixedInputs x y u C * V) D) :
    #D + 1 < #(mixedInputs x y u C * V) := by
  have h : Multiple {1,x⁻¹} {1,x,y} 1 :=
    ⟨1,by simp,1,by simp,x⁻¹,by simp,x,by simp,(inv_ne_one.mpr d.grid.xne).symm,
      by simp,by simp⟩
  have r : ({u,u*y⁻¹} : Finset G) ⊆ rowSet {1,x⁻¹,u,u*y⁻¹} {1,x,y} u := by
    intro t ht
    rcases mem_insert.mp ht with e|e
    · exact mem_rowSet.mpr ⟨by simp [e],1,by simp,by simp [e]⟩
    rw [mem_singleton.mp e]
    exact mem_rowSet.mpr ⟨by simp,y,by simp,by simp⟩
  have n : u ≠ u*y⁻¹ := fun e => inv_ne_one.mpr d.grid.yne
    (mul_left_cancel (e.symm.trans (mul_one _).symm))
  exact d.marked.pad_cost d.up d.bad d.full d.size d.last pr (MixedRows.parts x y u)
    d.disjoint h r (by simp) (by simp) n d.keeps ne out

theorem MixedRows.contact_margin (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    (ne : V.Nonempty) :
    #(mixedContacts x y u C * V) + 1 < #(mixedInputs x y u C * V) :=
  d.pad_contacts pr ne (d.inputs.product V)

theorem MixedRows.two_spare (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) :
    #(mixedContacts x y u C) + 2 ≤ #(mixedInputs x y u C) := by
  have g := d.contact_margin pr (show (1 : Finset G).Nonempty from ⟨1,by simp⟩)
  rw [mul_one,mul_one] at g
  exact g

theorem MixedRows.nine (d : MixedRows x y u C) (size : #C = 5)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) :
    #(mixedContacts x y u C) + 2 * #(doubleEnds x y C ∩ otherEnds x y C) ≤ 9 ∧
    totalSingles {1,x⁻¹} {1,y⁻¹} {1,x,y} C +
      4 * #(doubleEnds x y C ∩ otherEnds x y C) ≤ 18 := by
  have a := d.two_spare pr
  have b := d.eleven size
  have c := d.cover_contacts
  omega

#print axioms MixedRows.keeps
#print axioms MixedRows.pad_contacts
#print axioms MixedRows.contact_margin
#print axioms MixedRows.two_spare
#print axioms MixedRows.nine

end Kourovka.«20.12»
