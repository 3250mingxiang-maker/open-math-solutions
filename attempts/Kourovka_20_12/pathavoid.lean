/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import splitfive
public import treeescape

/-!
# Kourovka 20.12. Opposite forbidden letters exclude an extra crossing
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem TwoLayers.no_path (d : TwoLayers x y u C) (size : #C ≤ 5) : u ≠ y*x := by
  intro h
  subst u
  obtain ⟨dir,_,a,b,c,t⟩ := d.path_tree rfl size
  apply tree_open d dir t.cols t.left
  simpa only [mul_one] using t.right

theorem TwoLayers.no_crossing (d : TwoLayers x y u C) (size : #C ≤ 5)
    (hi : i ∈ ({1,x,y} : Finset G)) (hj : j ∈ ({1,x,y} : Finset G))
    (p : i ≠ 1) (q : i ≠ u) (e : i = u*x⁻¹*j) : False := by
  have jx : j ≠ x := fun k => q (by rw [e,k,inv_mul_cancel_right])
  simp only [mem_insert,mem_singleton] at hi hj
  have i' := hi.resolve_left p
  have j' : j = 1 ∨ j = y := by tauto
  rcases i' with h|h <;> rcases j' with k|k <;> rw [h,k] at e
  · rw [mul_one] at e
    have r : u = x*x := by rw [← mul_inv_cancel_right u x⁻¹,← e,inv_inv]
    exact d.not_commute (by rw [r];exact (Commute.refl x).mul_left (Commute.refl x))
  · apply d.reverse.flip.no_path size
    calc
      u⁻¹ = x⁻¹*y*(u*x⁻¹*y)⁻¹ := by group
      _ = _ := by rw [← e]
  · apply d.no_path size
    rw [mul_one] at e
    rw [e,inv_mul_cancel_right]
  have f : u*x⁻¹ = 1 := mul_right_cancel (e.symm.trans (one_mul _).symm)
  exact d.not_commute (by rw [mul_inv_eq_one.mp f])

theorem TwoLayers.no_return_crossing (d : TwoLayers x y u C) (size : #C ≤ 5)
    (hi : i ∈ ({1,x,y} : Finset G)) (hj : j ∈ ({1,x,y} : Finset G))
    (p : x⁻¹*i ≠ 1) (q : x⁻¹*i ≠ u) (e : x⁻¹*i = u*j) : False := by
  apply d.reverse.no_crossing size hj hi
  · exact fun k => q (by rw [e,k,mul_one])
  · exact fun k => p (by rw [e,k,mul_inv_cancel])
  rw [mul_assoc,e,inv_mul_cancel_left]

theorem TwoLayers.lift_rows (d : TwoLayers x y u C) :
    rowSet {1,x⁻¹,u,u*x⁻¹} {1,x,y} 1 = {1,x⁻¹} ∧
    rowSet {1,x⁻¹,u,u*x⁻¹} {1,x,y} u = {u,u*x⁻¹} := by
  have ne : (1:G) ≠ x⁻¹ := (inv_ne_one.mpr d.xne).symm
  have nu : u ≠ u*x⁻¹ := fun h => ne (mul_left_cancel ((mul_one _).trans h))
  constructor
  · symm
    apply eq_of_subset_of_card_le _ (by rw [d.marked.left];simp [ne])
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_rowSet.mpr ⟨by simp,1,by simp,by simp⟩,
      mem_rowSet.mpr ⟨by simp,x,by simp,by simp⟩⟩
  symm
  apply eq_of_subset_of_card_le _ (by rw [d.marked.right];simp [nu])
  rw [insert_subset_iff,singleton_subset_iff]
  exact ⟨mem_rowSet.mpr ⟨by simp,1,by simp,by simp⟩,
    mem_rowSet.mpr ⟨by simp,x,by simp,by simp⟩⟩


theorem TwoLayers.parallel_extra (d : TwoLayers x y u C) (size : #C ≤ 5)
    (h : Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} t) (p : t ≠ 1) (q : t ≠ u) :
    ({1,u} : Finset G) ⊆ rowSet {1,x⁻¹,u,u*x⁻¹} {1,x,y} t ∨
    ({x⁻¹,u*x⁻¹} : Finset G) ⊆ rowSet {1,x⁻¹,u,u*x⁻¹} {1,x,y} t := by
  obtain ⟨a,ha,ax⟩ := d.marked.symm.crosses d.up d.bad d.full d.size d.last h q
  obtain ⟨b,hb,bx⟩ := d.marked.crosses d.up d.bad d.full d.size d.last h p
  rw [d.lift_rows.1,mem_insert,mem_singleton] at ha
  rw [d.lift_rows.2,mem_insert,mem_singleton] at hb
  obtain ⟨_,i,hi,e⟩ := mem_rowSet.mp ax
  obtain ⟨_,j,hj,f⟩ := mem_rowSet.mp bx
  simp only [insert_subset_iff,singleton_subset_iff]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact .inl ⟨ax,bx⟩
  · rw [one_mul] at e
    exact (d.no_crossing size hi hj (e ▸ p) (e ▸ q) (e.trans f.symm)).elim
  · exact (d.no_return_crossing size hi hj (e ▸ p) (e ▸ q) (e.trans f.symm)).elim
  exact .inr ⟨ax,bx⟩

#print axioms TwoLayers.no_path
#print axioms TwoLayers.no_crossing
#print axioms TwoLayers.no_return_crossing
#print axioms TwoLayers.lift_rows
#print axioms TwoLayers.parallel_extra

end Kourovka.«20.12»
