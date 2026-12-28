/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import row_tests

/-!
# Kourovka 20.12. A triangle on three middle letters for any middle size

For any three leading rows, a conjugation taking one row ratio to an
integer power of itself is sufficient. Two normal forms for a triangle
of repeated products reduce to the exponents -1 and 1.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {a b c p q r : G} {B C : Finset G}

omit [DecidableEq G] in
theorem row_power_chain {n : ℤ}
    (e : a*b⁻¹ * (c*a⁻¹) * (a*b⁻¹)⁻¹ = (c*a⁻¹)^n) (i : ℕ) :
    ∃ k : ℤ, rowConj a b c i = (c*a⁻¹)^k := by
  induction i with
  | zero => exact ⟨1, by simp [rowConj]⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨n*k, ?_⟩
    rw [← rowConj_step, hk, zpow_mul, ← e]
    exact (map_zpow (MulAut.conj (a*b⁻¹)) (c*a⁻¹) k)

theorem three_rows_power (h2 : HasUniqueNProd 2 G) (hb : B.Nonempty) (hc : C.Nonempty)
    {n : ℤ} (e : a*b⁻¹ * (c*a⁻¹) * (a*b⁻¹)⁻¹ = (c*a⁻¹)^n) :
    Triple {a,b,c} B C := by
  by_contra bad
  obtain ⟨i,_,_,miss⟩ := bad_conjugates h2 bad hb hc
  obtain ⟨k,hk⟩ := row_power_chain e i
  rw [hk] at miss
  exact miss ((Commute.refl _).zpow_right k)

/-- The middle pairs in row order 01,02,12 are 01,12,20.
The auxiliary letters p,q,r need not exhaust the middle factor. -/
theorem three_rows_triangle_one (h2 : HasUniqueNProd 2 G) (hb : B.Nonempty) (hc : C.Nonempty)
    (e : a*p = b*q) (f : a*q = c*r) (g : b*r = c*p) :
    Triple {a,b,c} B C := by
  apply three_rows_power h2 hb hc (n := -1)
  rw [zpow_neg_one]
  apply mul_right_cancel (b := a*q)
  calc
    _ = a*b⁻¹ * (c*a⁻¹) * (b*q) := by group
    _ = a*b⁻¹ * (c*p) := by rw [← e]; group
    _ = a*r := by rw [← g]; group
    _ = (c*a⁻¹)⁻¹ * (a*q) := by rw [f]; group

/-- The middle pairs in row order 01,02,12 are 01,21,20. -/
theorem three_rows_triangle_two (h2 : HasUniqueNProd 2 G) (hb : B.Nonempty) (hc : C.Nonempty)
    (e : a*p = b*q) (f : a*r = c*q) (g : b*r = c*p) :
    Triple {a,b,c} B C := by
  apply three_rows_power h2 hb hc (n := 1)
  rw [zpow_one]
  apply mul_right_cancel (b := a*q)
  calc
    _ = a*b⁻¹ * (c*a⁻¹) * (b*q) := by group
    _ = a*b⁻¹ * (c*p) := by rw [← e]; group
    _ = a*r := by rw [← g]; group
    _ = c*a⁻¹ * (a*q) := by rw [f]; group

#print axioms row_power_chain
#print axioms three_rows_power
#print axioms three_rows_triangle_one
#print axioms three_rows_triangle_two
end Kourovka.«20.12»
