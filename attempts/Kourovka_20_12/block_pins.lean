/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import block_partners
public import ray_columns

/-!
# Kourovka 20.12. Each protected value remembers both its layer and its pair
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem TwoLayers.phase (d : TwoLayers x y u C) (hi : i ∈ ({1,u} : Finset G))
    (hj : j ∈ ({1,u} : Finset G)) (hp : p ∈ fiveGrid x y) (e : j*p = i) : j = i := by
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with l|l <;> rcases hj with r|r
  · rw [l,r]
  · rw [l,r] at e
    exact (d.reverse.step_off ((eq_inv_of_mul_eq_one_right e) ▸ hp)).elim
  · rw [l,r,one_mul] at e
    exact (d.step_off (e ▸ hp)).elim
  rw [l,r]

theorem TwoBlocks.pin_prefix (d : TwoBlocks x y u C P Q a b) (pa : P = {a,y⁻¹*a}) :
    Pinned u {1,x⁻¹} {1,x,y} C P (y⁻¹*a) := by
  intro i hi j hj v hv c hc e
  have m : j*v ∈ (({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}) := by
    rw [← four_ordered,mul_assoc]
    exact mul_mem_mul hj hv
  have k := d.prefix_partner pa hi m hc (by rw [mul_assoc,e])
  rw [five_grid] at hv
  exact ⟨d.layers.phase hi hj hv k.1,by rw [k.2,pa];simp⟩

theorem TwoBlocks.pin_suffix (d : TwoBlocks x y u C P Q a b) (pa : P = {a,y⁻¹*a}) :
    Pinned u {1,x⁻¹} {1,x,y} C P (x⁻¹*a) := by
  intro i hi j hj v hv c hc e
  obtain ⟨l,hl,s,hs,rfl⟩ := mem_mul.mp hv
  have k := d.suffix_partner pa hi
    (show j*l ∈ ({1,x⁻¹,u,u*x⁻¹} : Finset G) by
      rw [← four_ordered];exact mul_mem_mul hj hl)
    (mul_mem_mul hs hc) (by simpa only [mul_assoc] using e)
  have p : l*x ∈ fiveGrid x y := by rw [← five_grid];exact mul_mem_mul hl (by simp)
  refine ⟨d.layers.phase hi hj p (by rw [← mul_assoc,k.1,inv_mul_cancel_right]),?_⟩
  rw [d.eq,mem_union] at hc
  apply hc.resolve_right
  intro cq
  have base : a ∈ (({1,x,y} : Finset G)*P) := mem_mul.mpr ⟨1,by simp,a,d.left.mem,one_mul _⟩
  exact disjoint_left.mp d.suffix_apart base (k.2 ▸ mul_mem_mul hs cq)

#print axioms TwoLayers.phase
#print axioms TwoBlocks.pin_prefix
#print axioms TwoBlocks.pin_suffix

end Kourovka.«20.12»
