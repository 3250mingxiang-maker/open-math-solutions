/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import suffixtree

/-!
# Kourovka 20.12. Two available rows with different forbidden letters determine the last set
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem both_available (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (ca : #A = 4)
    (cb : #B = 3) (hc : C.Nonempty) (only : ∀ z, Available A B C z → z = i ∨ z = j) :
    Available A B C i ∧ Available A B C j := by
  obtain ⟨a,b,ne,ha,hb⟩ := two_available h2 bad ca cb hc
  rcases only a ha with rfl|rfl <;> rcases only b hb with rfl|rfl
  · contradiction
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩
  contradiction

theorem Marking.split_five (d : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (ca : #A = 4) (cb : #B = 3) (hc : C.Nonempty)
    (only : ∀ r, Available A B C r → r = i ∨ r = j)
    (hx : Uses A B p x) (hz : Uses A B p z) (hy : y ∈ B)
    (xz : x ≠ z) (xy : x ≠ y) (zy : z ≠ y)
    (ri : Multiple A B (i*z)) (rj : Multiple A B (j*x)) (size : #C ≤ 5) :
    #C = 5 ∧ ∃ a b c, SuffixTree A B C i j x z y a b c := by
  obtain ⟨l,r⟩ := both_available h2 bad ca cb hc only
  have d' := split_of_collisions bad cb l.1 r.1 only hz.1 hx.1 xz.symm ri rj
  have a := collision_required bad cb l.1 hz.1 ri hx.1 xz
  have b := collision_required bad cb l.1 hz.1 ri hy zy.symm
  have c := collision_required bad cb r.1 hx.1 rj hz.1 xz.symm
  have e := collision_required bad cb r.1 hx.1 rj hy xy.symm
  obtain ⟨U,hu⟩ := a.starts b xy h2 bad cb l r.1 only hx.1 rj
  obtain ⟨V,hv⟩ := c.starts e zy h2 bad cb r l.1 d'.swap.only hz.1 ri
  have k := d.joint_spare h2 bad ca cb hc hx hz
  exact d'.tree hu hv hx.1 hy xy zy (by omega) size

theorem TwoLayers.extra_directions (d : TwoLayers x y u C)
    (h : Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} t) (p : t ≠ 1) (q : t ≠ u) :
    Directions x y := by
  obtain ⟨a,b,c⟩ := d.marked.all_beyond d.up d.bad d.full d.size d.last h p q rfl
    (identity_amenable G)
  simp only [MonoidHom.id_apply,inv_one,one_mul] at a b c
  exact ⟨a,b,c⟩

theorem TwoLayers.path_tree (d : TwoLayers x y u C) (p : u = y*x) (size : #C ≤ 5) :
    Directions x y ∧ #C = 5 ∧ ∃ a b c,
      SuffixTree {1,x⁻¹,u,u*x⁻¹} {1,x,y} C x⁻¹ u 1 x y a b c := by
  have endrow : u*x⁻¹ = y := by rw [p,mul_inv_cancel_right]
  have yu : y ≠ u := by
    intro e
    exact d.xne (mul_left_cancel (show y*x = y*1 by rw [← p,mul_one,e]))
  have m : Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} y :=
    ⟨1,by simp,y,by simp,u*x⁻¹,by simp,1,by simp,by rw [endrow];exact d.yne.symm,
      one_mul _,by rw [endrow,mul_one]⟩
  have only : ∀ z, Available {1,x⁻¹,u,u*x⁻¹} {1,x,y} C z → z = x⁻¹ ∨ z = u := by
    intro z hz
    have no := d.marked.extra_outside d.bad d.full d.size m d.yne yu hz
    have n : z ≠ 1 := fun e => no (mem_rowSet.mpr ⟨hz.1,y,by simp,by rw [e,one_mul]⟩)
    have k : z ≠ u*x⁻¹ :=
      fun e => no (mem_rowSet.mpr ⟨hz.1,1,by simp,by rw [e,mul_one,endrow]⟩)
    have h := hz.1
    simp only [mem_insert,mem_singleton] at h
    tauto
  refine ⟨d.extra_directions m d.yne yu,?_⟩
  apply d.marked.split_five d.up d.bad d.full d.size d.last only
    ⟨by simp,1,by simp,by simp⟩ ⟨by simp,x⁻¹,by simp,by simp⟩ (by simp)
    d.xne.symm d.yne.symm (three_distinct d.size rfl).2.2 _ _ size
  · rw [inv_mul_cancel];exact d.marked.first.multiple d.bad
  rw [mul_one];exact d.marked.second.multiple d.bad

#print axioms both_available
#print axioms Marking.split_five
#print axioms TwoLayers.extra_directions
#print axioms TwoLayers.path_tree

end Kourovka.«20.12»
