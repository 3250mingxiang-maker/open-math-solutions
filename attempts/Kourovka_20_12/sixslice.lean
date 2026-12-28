/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import two_slices

/-!
# Kourovka 20.12. Six values remaining after deleting the two grouped endpoints
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

def sixGrid (x y : G) : Finset G := {1,x,y,x⁻¹*y,x*y⁻¹,x⁻¹*y⁻¹}

theorem pair_six (x y : G) : pairGrid x y = sixGrid x y ∪ {x⁻¹,y⁻¹} := by
  rw [pairGrid,grid_last]
  ext t
  simp only [sixGrid,axisThree,fiveGrid,band,image_insert,image_singleton,one_mul,
    mem_insert,mem_union,mem_singleton]
  tauto

theorem six_le (x y : G) : #(sixGrid x y) ≤ 6 := by
  unfold sixGrid
  apply (card_insert_le _ _).trans
  repeat (apply Nat.add_le_add_right _ 1; apply (card_insert_le _ _).trans)
  simp

theorem TwoLayers.six_size (d : TwoLayers x y u C) (hy : Beyond x y) :
    #(sixGrid x y) = 6 ∧ Disjoint (sixGrid x y) {x⁻¹,y⁻¹} := by
  have cnt := d.pair_count hy
  rw [pair_six] at cnt
  have le := card_union_le (sixGrid x y) {x⁻¹,y⁻¹}
  have l := six_le x y
  have k : #({x⁻¹,y⁻¹} : Finset G) ≤ 2 := card_le_two
  have e := card_union_add_card_inter (sixGrid x y) {x⁻¹,y⁻¹}
  exact ⟨by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

theorem six_rows (x y : G) : #(sites (Subgroup.zpowers x) (sixGrid x y)) ≤ 3 := by
  let J := Subgroup.zpowers x
  have sub : sites J (sixGrid x y) ⊆ sites J {1,y,y⁻¹} := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_sites.mp hz
    have a := at_site J (by simp : (1:G) ∈ ({1,y,y⁻¹} : Finset G))
    have b := at_site J (by simp : y ∈ ({1,y,y⁻¹} : Finset G))
    have c := at_site J (by simp : y⁻¹ ∈ ({1,y,y⁻¹} : Finset G))
    have h : x ∈ J := Subgroup.mem_zpowers _
    simp only [sixGrid,mem_insert,mem_singleton] at hp
    rcases hp with e|e|e|e|e|e <;> rw [e]
    · exact a
    · rw [show position J x = position J 1 by simpa only [mul_one] using stable_site h 1]
      exact a
    · exact b
    · rw [stable_site (J.inv_mem h)];exact b
    · rw [stable_site h];exact c
    rw [stable_site (J.inv_mem h)];exact c
  exact (card_le_card sub).trans ((sites_le _ _).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)))

theorem TwoLayers.six_lower (d : TwoLayers x y u C) :
    3 ≤ #(sites (Subgroup.zpowers u) (sixGrid x y)) := by
  classical
  let J := Subgroup.zpowers u
  by_contra! few
  have sub : fiveGrid x y ⊆ insert x⁻¹ (sixGrid x y) := by
    simp [fiveGrid,sixGrid,insert_subset_iff,singleton_subset_iff]
  have cover : sites J (fiveGrid x y) ⊆ insert (position J x⁻¹) (sites J (sixGrid x y)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_sites.mp hz
    rcases mem_insert.mp (sub hv) with e|f
    · exact mem_insert.mpr (.inl (by rw [e]))
    exact mem_insert_of_mem (at_site J f)
  have sm : #(sites J (fiveGrid x y)) ≤ 3 := by
    have k := (card_le_card cover).trans (card_insert_le _ _)
    exact k.trans (by exact Nat.succ_le_of_lt few)
  have tip : position J x⁻¹ ∈ sites J (sixGrid x y) := by
    rcases d.tips sm with h|h
    · rw [← h.2];exact at_site _ (by simp [sixGrid])
    rw [← h.1];exact at_site _ (by simp [sixGrid])
  rw [insert_eq_of_mem tip] at cover
  exact few.not_ge (d.five_sites.trans (card_le_card cover))

#print axioms pair_six
#print axioms six_le
#print axioms TwoLayers.six_size
#print axioms six_rows
#print axioms TwoLayers.six_lower

end Kourovka.«20.12»
