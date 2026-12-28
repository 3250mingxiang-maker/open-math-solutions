/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import three_rows

/-!
# Kourovka 20.12. A six-cycle in the column-product incidence graph

The first two successive edge colors are a,b. The other four lie
in {a,b,c}. All consecutive colors, including the last and first,
are different. The repeated products need not have exactly two lifts.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {a b c p q r u v w z : G} {B C : Finset G}

omit [DecidableEq G] in
theorem inverse_step (e : a*p = b*q) : p⁻¹ * (a⁻¹*b) = q⁻¹ := by
  rw [← mul_assoc, ← mul_inv_rev, e]
  group

theorem alternating_impossible (h2 : HasUniqueNProd 2 G) (ab : a ≠ b)
    (e : a*p = b*q) (f : a*q = b*r) (g : a*r = b*p) : False := by
  have hn : a⁻¹*b ≠ 1 := fun h => ab (inv_mul_eq_one.mp h)
  obtain ⟨x,hx,out⟩ := shift_exit h2 hn
    (show ({p⁻¹,q⁻¹,r⁻¹} : Finset G).Nonempty from ⟨p⁻¹, by simp⟩)
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact out (by rw [inverse_step e]; simp)
  · exact out (by rw [inverse_step f]; simp)
  exact out (by rw [inverse_step g]; simp)

theorem three_rows_repeated (h2 : HasUniqueNProd 2 G) (hb : B.Nonempty) (hc : C.Nonempty)
    (e : a*p = b*q) (f : a*q = b*r) (g : a*r = c*p) :
    Triple {a,b,c} B C := by
  have h : c*a⁻¹ = (a*b⁻¹)^2 := by
    apply mul_right_cancel (b := a*p)
    calc
      _ = c*p := by group
      _ = a*r := g.symm
      _ = a*b⁻¹ * (a*q) := by rw [f]; group
      _ = (a*b⁻¹)^2 * (a*p) := by
        rw [e, pow_two, mul_assoc (a*b⁻¹) (a*b⁻¹) (b*q), mul_assoc a b⁻¹ (b*q),
          inv_mul_cancel_left]
  apply three_rows_power h2 hb hc (n := 1)
  rw [zpow_one,h,((Commute.refl (a*b⁻¹)).pow_right 2).eq,mul_inv_cancel_right]

theorem three_rows_cycle (h2 : HasUniqueNProd 2 G) (hb : B.Nonempty) (hc : C.Nonempty)
    (hu : u ∈ ({a,b,c} : Finset G)) (hv : v ∈ ({a,b,c} : Finset G))
    (hw : w ∈ ({a,b,c} : Finset G)) (hz : z ∈ ({a,b,c} : Finset G))
    (ab : a ≠ b) (bu : b ≠ u) (uv : u ≠ v) (vw : v ≠ w) (wz : w ≠ z) (za : z ≠ a)
    (e : a*p = b*q) (f : u*q = v*r) (g : w*r = z*p) :
    Triple {a,b,c} B C := by
  have bac : ({a,b,c} : Finset G) = {b,a,c} := by ext; simp; tauto
  have acb : ({a,b,c} : Finset G) = {a,c,b} := by ext; simp; tauto
  have bca : ({a,b,c} : Finset G) = {b,c,a} := by ext; simp; tauto
  simp only [mem_insert,mem_singleton] at hu hv hw hz
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    rcases hw with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;> try contradiction
  · exact (alternating_impossible h2 ab e f g).elim
  · exact three_rows_repeated h2 hb hc e f g
  · rw [bac]; exact three_rows_repeated h2 hb hc f.symm e.symm g.symm
  · exact three_rows_repeated h2 hb hc g e f
  · rw [acb]; exact three_rows_repeated h2 hb hc f g e
  · exact three_rows_triangle_one h2 hb hc e f g
  · exact three_rows_triangle_two h2 hb hc e f.symm g
  · rw [bac]; exact three_rows_triangle_one h2 hb hc e.symm g.symm f.symm
  · rw [bac]; exact three_rows_repeated h2 hb hc e.symm g.symm f.symm
  · rw [acb]; exact three_rows_triangle_one h2 hb hc g e f
  rw [bca]; exact three_rows_repeated h2 hb hc g.symm f.symm e.symm

#print axioms inverse_step
#print axioms alternating_impossible
#print axioms three_rows_repeated
#print axioms three_rows_cycle
end Kourovka.«20.12»
