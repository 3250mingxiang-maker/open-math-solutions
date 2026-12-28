/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import exact72

/-!
# Kourovka 20.12. The matching forced by an extra parallel prefix
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

/-- Two disjoint edges with the same ratio leave at most one more column. -/
theorem matched_columns (xy : x ≠ y) (sep : Disjoint (ratioPair x y a) (ratioPair x y b))
    (sub : ratioPair x y a ∪ ratioPair x y b ⊆ C) (size : #C ≤ 5) :
    (#C = 4 ∧ C = ratioPair x y a ∪ ratioPair x y b) ∨
    (#C = 5 ∧ ∃ w, C = ratioPair x y a ∪ ratioPair x y b ∪ {w}) := by
  have four : #(ratioPair x y a ∪ ratioPair x y b) = 4 := by
    rw [card_union_of_disjoint sep,ratio_card xy,ratio_card xy]
  have lower := card_le_card sub
  by_cases e : #C = 4
  · exact .inl ⟨e,(eq_of_subset_of_card_le sub (by omega)).symm⟩
  have five : #C = 5 := by omega
  have one := card_sdiff_of_subset sub
  rw [five,four] at one
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  refine .inr ⟨five,w,?_⟩
  rw [← hw,union_sdiff_of_subset sub]

theorem TwoLayers.parallel_matching (d : TwoLayers x y u C) (p : u = y*x⁻¹) :
    Directions x y ∧ ∃ a b, Disjoint (ratioPair 1 y a) (ratioPair 1 y b) ∧
      ratioPair 1 y a ∪ ratioPair 1 y b ⊆ C := by
  have endrow : u*x = y := by rw [p,inv_mul_cancel_right]
  have yu : y ≠ u := by
    intro e
    exact d.xne (mul_left_cancel (show u*x = u*1 by rw [endrow,mul_one,e]))
  have m : Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} y :=
    ⟨1,by simp,y,by simp,u,by simp,x,by simp,d.une.symm,one_mul _,endrow⟩
  have only : ∀ z, Available {1,x⁻¹,u,u*x⁻¹} {1,x,y} C z → z = x⁻¹ ∨ z = u*x⁻¹ := by
    intro z hz
    have no := d.marked.extra_outside d.bad d.full d.size m d.yne yu hz
    have n : z ≠ 1 := fun e => no (mem_rowSet.mpr ⟨hz.1,y,by simp,by rw [e,one_mul]⟩)
    have k : z ≠ u := fun e => no (mem_rowSet.mpr ⟨hz.1,x,by simp,by rw [e,endrow]⟩)
    have h := hz.1
    simp only [mem_insert,mem_singleton] at h
    tauto
  obtain ⟨l,r⟩ := both_available d.up d.bad d.full d.size d.last only
  have i : Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} (x⁻¹*x) := by
    rw [inv_mul_cancel];exact d.marked.first.multiple d.bad
  have j : Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} (u*x⁻¹*x) := by
    rw [inv_mul_cancel_right];exact d.marked.second.multiple d.bad
  have hx : x ∈ ({1,x,y} : Finset G) := by simp
  have h := collision_required d.bad d.size l.1 hx i (by simp) d.xne.symm
  have k := collision_required d.bad d.size l.1 hx i (by simp) (three_distinct d.size rfl).2.2.symm
  obtain ⟨a,b,ha,hb,sep⟩ := h.matching k d.yne.symm d.up d.bad d.size l r.1 only hx j
  exact ⟨d.extra_directions m d.yne yu,a,b,sep,union_subset ha.1 hb.1⟩

#print axioms matched_columns
#print axioms TwoLayers.parallel_matching

end Kourovka.«20.12»
