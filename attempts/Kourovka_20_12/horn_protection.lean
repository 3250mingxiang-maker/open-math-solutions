/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_grid
public import bothpartners

/-!
# Kourovka 20.12. Forcing a protected level at each marked suffix
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- All representations of the specified product use one given level
and one of the columns in K. The level may still have two rows. -/
def ProtectedAt (x y u : G) (C : Finset G) (h p : G) (K : Finset G) : Prop :=
  ∀ i ∈ ({1,u} : Finset G), ∀ a ∈ ({1,x⁻¹} : Finset G), ∀ b ∈ ({1,x,y} : Finset G),
    ∀ c ∈ C, i*a*b*c = p → i = h ∧ c ∈ K

theorem Active.last_cut (act : Active C⁻¹ B⁻¹ A⁻¹ t⁻¹) :
    ∃ a ∈ A, UniqueMul A (B*C) a t := by
  obtain ⟨_,b,hb,g⟩ := act
  obtain ⟨a,ha,rfl⟩ := mem_inv.mp hb
  refine ⟨a,ha,?_⟩
  intro i v hi hv e
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_mul.mp hv
  have k : (x*z)⁻¹ ∈ C⁻¹*B⁻¹ := by
    rw [mul_inv_rev]
    exact mul_mem_mul (inv_mem_inv hz) (inv_mem_inv hx)
  obtain ⟨l,r⟩ := g k (inv_mem_inv hi) (by rw [← mul_inv_rev,e,mul_inv_rev])
  exact ⟨inv_injective r,inv_injective l⟩

theorem full_row {h : G} (hh : h ∈ ({1,u} : Finset G)) (a' : a ∈ ({1,x⁻¹} : Finset G)) :
    h*a ∈ ({1,x⁻¹,u,u*x⁻¹} : Finset G) := by
  rw [← four_ordered]
  exact mul_mem_mul hh a'

theorem level_in_grid (ha : a ∈ ({1,x⁻¹} : Finset G)) (y : G) : a ∈ fiveGrid x y := by
  rw [← five_grid]
  simpa only [mul_one] using mul_mem_mul ha (show (1:G) ∈ ({1,x,y} : Finset G) by simp)

theorem TwoLayers.level_multiple (d : TwoLayers x y u C) (size : #C ≤ 5)
    (hi : i ∈ ({1,u} : Finset G)) :
    Multiple {1,x⁻¹,u,u*x⁻¹} {1,x,y} i :=
  (d.exact_prefixes size).mpr (by simpa only [mem_insert,mem_singleton] using hi)

theorem TwoLayers.first_cut (d : TwoLayers x y u C) (size : #C ≤ 5) (hc : c ∈ C)
    (act : Active C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*x⁻¹} : Finset G)⁻¹ c⁻¹) :
    ∃ h ∈ ({1,u} : Finset G), ProtectedAt x y u C h (h*x⁻¹*c) {c,y⁻¹*c} := by
  obtain ⟨r,hr,un⟩ := act.last_cut
  rw [← four_ordered] at hr
  obtain ⟨h,hh,k,hk,rfl⟩ := mem_mul.mp hr
  have rep := d.level_multiple size hh
  have eq : k = x⁻¹ := by
    rcases mem_insert.mp hk with rfl|g
    · rw [mul_one] at un
      exact False.elim (collision_excluded
        (show Multiple _ _ (h*(1:G)) from by rw [mul_one];exact rep) un hc (one_mul _))
    exact mem_singleton.mp g
  subst k
  refine ⟨h,hh,?_⟩
  intro i hi a ha b hb z hz e
  rw [mul_assoc (i*a)] at e
  obtain ⟨l,r⟩ := un (full_row hi ha) (mul_mem_mul hb hz) e
  refine ⟨(d.grid_inj size hi hh (level_in_grid ha y) (by simp [fiveGrid]) l).1,?_⟩
  simp only [mem_insert,mem_singleton] at hb ⊢
  rcases hb with rfl|hbx|rfl
  · exact .inl ((one_mul _).symm.trans r)
  · subst b
    exact False.elim (collision_excluded
      (show Multiple _ _ (h*x⁻¹*x) from by rw [inv_mul_cancel_right];exact rep) un hz r)
  exact .inr (eq_inv_mul_iff_mul_eq.mpr r)

theorem TwoLayers.second_cut (d : TwoLayers x y u C) (size : #C ≤ 5) (hc : c ∈ C)
    (act : Active C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*x⁻¹} : Finset G)⁻¹ (x*c)⁻¹) :
    ∃ h ∈ ({1,u} : Finset G), ProtectedAt x y u C h (h*x*c) {c,y⁻¹*x*c} := by
  obtain ⟨r,hr,un⟩ := act.last_cut
  rw [← four_ordered] at hr
  obtain ⟨h,hh,k,hk,rfl⟩ := mem_mul.mp hr
  have rep := d.level_multiple size hh
  have eq : k = 1 := by
    rcases mem_insert.mp hk with g|g
    · exact g
    rw [mem_singleton.mp g] at un
    exact False.elim (collision_excluded
      (show Multiple _ _ (h*x⁻¹*x) from by rw [inv_mul_cancel_right];exact rep) un hc rfl)
  subst k
  rw [mul_one] at un
  refine ⟨h,hh,?_⟩
  intro i hi a ha b hb z hz e
  rw [mul_assoc (i*a),mul_assoc h] at e
  obtain ⟨l,r⟩ := un (full_row hi ha) (mul_mem_mul hb hz) e
  refine ⟨(d.grid_inj size hi hh (level_in_grid ha y) (by simp [fiveGrid] : (1:G) ∈ _)
    (l.trans (mul_one _).symm)).1,?_⟩
  simp only [mem_insert,mem_singleton] at hb ⊢
  rcases hb with rfl|rfl|rfl
  · exact False.elim (collision_excluded
      (show Multiple _ _ (h*(1:G)) from by rw [mul_one];exact rep) un hz r)
  · exact .inl (mul_left_cancel r)
  exact .inr (by rw [mul_assoc];exact eq_inv_mul_iff_mul_eq.mpr r)

#print axioms Active.last_cut
#print axioms full_row
#print axioms level_in_grid
#print axioms TwoLayers.level_multiple
#print axioms TwoLayers.first_cut
#print axioms TwoLayers.second_cut

end Kourovka.«20.12»
