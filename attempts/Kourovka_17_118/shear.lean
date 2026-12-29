import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- The two-coordinate operation used in the primitive-lift argument.
   It uses only invertible shears, even when a point has x=0. -/
namespace Kourovka.«17.118».Shear
open Finset

variable {p : ℕ} [Fact p.Prime]

def weighted (f : ZMod p → ZMod p → ZMod p) (x y : ZMod p) : ZMod p :=
  ∑ t : ZMod p, t⁻¹ * f x (y + t*x)

def marker (A B x y : ZMod p) : ZMod p := x * (A + B * y ^ (p-1))

theorem inv_sum (hp : 2 < p) : (∑ t : ZMod p, t⁻¹) = 0 := by
  have h := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 1 (by rw [ZMod.card]; omega)
  simpa using (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x ^ 1)).trans h

theorem shear_sum (hp : 2 < p) (A B x y : ZMod p) :
    weighted (marker A B) x y = B * x^2 / y := by
  by_cases hx : x = 0
  · simp [hx, weighted, marker]
  have g (t : ZMod p) :
      marker A B x (y + t*x) =
      x * (A+B) - if t = -y / x then x*B else 0 := by
    have e : y + t*x = 0 ↔ t = -y / x := by
      rw [eq_div_iff hx, add_comm y, eq_neg_iff_add_eq_zero]
    split
    · unfold marker
      rw [e.mpr (by assumption),zero_pow (by omega : p-1 ≠ 0)]
      ring
    · have hn : y + t*x ≠ 0 := mt e.mp (by assumption)
      unfold marker
      rw [ZMod.pow_card_sub_one_eq_one hn]
      ring
  unfold weighted
  simp_rw [g, mul_sub, mul_ite, mul_zero]
  rw [sum_sub_distrib, ← sum_mul, inv_sum hp]
  simp
  ring

theorem isolate (hp : 2 < p) (A B x y : ZMod p) :
    weighted (marker A B) (x+y) y - weighted (marker A B) (x-y) y =
      4 * x * B * y^(p-1) := by
  rw [shear_sum hp, shear_sum hp]
  by_cases hy : y = 0
  · simp [hy, zero_pow (by omega : p-1 ≠ 0)]
  rw [ZMod.pow_card_sub_one_eq_one hy]
  field_simp
  ring

#print axioms inv_sum
#print axioms shear_sum
#print axioms isolate
end Kourovka.«17.118».Shear
