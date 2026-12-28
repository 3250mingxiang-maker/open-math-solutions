/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import two_blocks

/-!
# Kourovka 20.12. Forced partners in a two-pair grid
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem Paired.letter (p : Paired x y a P) :
    ∃ z ∈ ({1,x} : Finset G), P = {a,y⁻¹*z*a} := by
  rcases p with e|e
  · exact ⟨1,by simp,by rw [e,mul_one]⟩
  exact ⟨x,by simp,e⟩

theorem mark_uses (hi : i ∈ ({1,u} : Finset G)) (hj : j ∈ ({1,x} : Finset G)) (y : G) :
    Uses {1,x⁻¹,u,u*x⁻¹} {1,x,y} i j := by
  rcases mem_insert.mp hj with rfl|f
  · refine ⟨by simp,i,?_,mul_one _⟩
    rw [← four_ordered]
    exact mem_mul.mpr ⟨i,hi,1,by simp,mul_one _⟩
  rw [mem_singleton.mp f]
  exact ⟨by simp,i*x⁻¹,by rw [← four_ordered];exact mul_mem_mul hi (by simp),
    inv_mul_cancel_right _ _⟩

theorem TwoBlocks.prefix_partner (d : TwoBlocks x y u C P Q a b)
    (pa : P = {a,y⁻¹*a}) (hi : i ∈ ({1,u} : Finset G)) :
    UniqueMul (({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}) C i (y⁻¹*a) := by
  let A : Finset G := {1,x⁻¹,u,u*x⁻¹}
  let B : Finset G := {1,x,y}
  have m : Multiple A B i := by
    rcases mem_insert.mp hi with rfl|f
    · exact d.layers.marked.first.multiple d.layers.bad
    rw [mem_singleton.mp f]
    exact d.layers.marked.second.multiple d.layers.bad
  obtain ⟨c,hc,r,hr,ne,uc,ur⟩ := m.partners d.layers.up d.layers.bad d.layers.full
    d.layers.size d.layers.last (d.size.le.trans (by decide))
  obtain ⟨z,hz,q⟩ := d.right.letter
  let R (c : G) := c ∈ C ∧ UniqueMul (A*B) C i c
  have limit (v : G) (hv : R v) : v = y⁻¹*a ∨ v = y⁻¹*z*b := by
    have avoid (k : G) (hk : k ∈ ({1,x} : Finset G)) (h : y⁻¹*k*v ∈ C) : False := by
      have e := ((mark_uses hi hk y).free_cell hv.2 (by simp [B] : y ∈ B) h
        (by rw [mul_assoc (y⁻¹),mul_inv_cancel_left])).1
      have n := (three_distinct d.layers.size rfl).2.2
      simp only [mem_insert,mem_singleton] at hk
      exact hk.elim (fun p => d.layers.yne (e.trans p)) (fun p => n (e.trans p).symm)
    have va : v ≠ a := fun e => avoid 1 (by simp) (by rw [e,d.eq,pa,mul_one];simp)
    have vb : v ≠ b := fun e => avoid z hz (by rw [e,d.eq,q];simp)
    have t := hv.1
    simp only [d.eq,pa,q,mem_union,mem_insert,mem_singleton] at t
    tauto
  exact (both_values (P := R) ⟨c,r,ne,⟨hc,uc⟩,⟨hr,ur⟩⟩ limit).1.2

theorem TwoBlocks.suffix_partner (d : TwoBlocks x y u C P Q a b)
    (pa : P = {a,y⁻¹*a}) (hi : i ∈ ({1,u} : Finset G)) :
    UniqueMul {1,x⁻¹,u,u*x⁻¹} (({1,x,y} : Finset G)*C) (i*x⁻¹) a := by
  let A : Finset G := {1,x⁻¹,u,u*x⁻¹}
  let B : Finset G := {1,x,y}
  have ha : a ∈ C := d.eq.symm ▸ mem_union_left Q d.left.mem
  have m : Multiple B C a :=
    ⟨1,by simp [B],a,ha,y,by simp [B],y⁻¹*a,by rw [d.eq,pa];simp,d.layers.yne.symm,
      one_mul _,mul_inv_cancel_left _ _⟩
  obtain ⟨v,hv,w,hw,ne,uv,uw⟩ := m.partners_right d.layers.up d.layers.bad
    d.size d.layers.size (by simp) (d.layers.full.le.trans (by decide))
  let R (j : G) := j ∈ A ∧ UniqueMul A (B*C) j a
  have limit (j : G) (hj : R j) : j = x⁻¹ ∨ j = u*x⁻¹ := by
    have no : ¬ Multiple A B (j*1) :=
      fun rep => collision_excluded rep hj.2 ha (one_mul _)
    rw [mul_one] at no
    have t := hj.1
    simp only [A,mem_insert,mem_singleton] at t
    rcases t with f|f|f|f
    · rw [f] at no
      exact (no (d.layers.marked.first.multiple d.layers.bad)).elim
    · exact .inl f
    · rw [f] at no
      exact (no (d.layers.marked.second.multiple d.layers.bad)).elim
    exact .inr f
  obtain ⟨l,r⟩ := both_values (P := R) ⟨v,w,ne,⟨hv,uv⟩,⟨hw,uw⟩⟩ limit
  rcases mem_insert.mp hi with rfl|e
  · rw [one_mul];exact l.2
  rw [mem_singleton.mp e];exact r.2

#print axioms Paired.letter
#print axioms mark_uses
#print axioms TwoBlocks.prefix_partner
#print axioms TwoBlocks.suffix_partner

end Kourovka.«20.12»
