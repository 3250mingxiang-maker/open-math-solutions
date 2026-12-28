/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import pathavoid

/-!
# Kourovka 20.12. No third prefix for the two different right-hand letters of case 72
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem Active.open_row (act : Active C⁻¹ B⁻¹ A⁻¹ (x*c)⁻¹) (hx : x ∈ B) (hc : c ∈ C) :
    ∃ i, Available A B C i ∧ ¬ Multiple A B (i*x) := by
  obtain ⟨_,a,ha,h⟩ := act
  obtain ⟨i,hi,rfl⟩ := mem_inv.mp ha
  have un : UniqueMul A (B*C) i (x*c) := by
    intro j v hj hv eq
    obtain ⟨b,hb,d,hd,rfl⟩ := mem_mul.mp hv
    have k : (b*d)⁻¹ ∈ C⁻¹*B⁻¹ := by
      rw [mul_inv_rev]
      exact mul_mem_mul (inv_mem_inv hd) (inv_mem_inv hb)
    obtain ⟨e,f⟩ := h k (inv_mem_inv hj) (by rw [← mul_inv_rev,eq,mul_inv_rev])
    exact ⟨inv_injective f,inv_injective e⟩
  exact ⟨i,⟨hi,x*c,mul_mem_mul hx hc,un⟩,fun m => collision_excluded m un hc rfl⟩

theorem TwoLayers.both_sides (d : TwoLayers x y u C) (size : #C ≤ 5)
    (first : ∃ a, Available {1,x⁻¹,u,u*x⁻¹} {1,x,y} C a ∧
        ¬ Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} (a*1))
    (second : ∃ b, Available {1,x⁻¹,u,u*x⁻¹} {1,x,y} C b ∧
        ¬ Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} (b*x)) :
    Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} t ↔ t = 1 ∨ t = u := by
  have m := d.marked.first.multiple d.bad
  have n := d.marked.second.multiple d.bad
  refine ⟨fun h => ?_,?_⟩
  · by_contra! miss
    rcases d.parallel_extra size h miss.1 miss.2 with k|k
    · obtain ⟨b,hb,no⟩ := second
      have off := fun g => d.marked.extra_outside d.bad d.full d.size h miss.1 miss.2 hb (k g)
      have mul := hb.1
      simp only [mem_insert,mem_singleton] at mul
      rcases mul with e|e|e|e
      · exact off (by simp [e])
      · rw [e,inv_mul_cancel] at no
        exact no m
      · exact off (by simp [e])
      rw [e,inv_mul_cancel_right] at no
      exact no n
    obtain ⟨a,ha,no⟩ := first
    have off := fun g => d.marked.extra_outside d.bad d.full d.size h miss.1 miss.2 ha (k g)
    have mul := ha.1
    simp only [mem_insert,mem_singleton] at mul
    rw [mul_one] at no
    rcases mul with e|e|e|e
    · exact no (e ▸ m)
    · exact off (by simp [e])
    · exact no (e ▸ n)
    exact off (by simp [e])
  rintro (rfl|rfl) <;> assumption

theorem exact_prefixes_72 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y x 1 x u v w) :
    Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} t ↔ t = 1 ∨ t = u := by
  let C : Finset G := {1,y⁻¹*1,v,y⁻¹*x*v,w}
  have d : TwoLayers x y u C := ⟨h2,g.bad,g.middle,by simp [C]⟩
  have act : Active C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*x⁻¹} : Finset G)⁻¹ (1*1)⁻¹ := by
    rw [one_mul];exact g.right.first
  exact d.both_sides g.cols.le (act.open_row (by simp) (by simp [C]))
    (g.right.second.open_row (by simp) (by simp))

#print axioms Active.open_row
#print axioms TwoLayers.both_sides
#print axioms exact_prefixes_72

end Kourovka.«20.12»
