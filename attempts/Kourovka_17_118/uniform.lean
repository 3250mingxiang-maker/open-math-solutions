import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- These are the scalar steps in the proof of the two-letter construction.
   No assertion here presupposes a successful group or a bound for a prime. -/
namespace Kourovka.«17.118».Uniform
open Finset
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem split_degree (hp : 5 ≤ p) (pr : p.Prime) :
    (∃ a : ℕ, p-1 = 4*a ∧ 0<a) ∨ (∃ a : ℕ, p-1 = 4*a+6 ∧ 7≤p) := by
  have e := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  by_cases h : p%4 = 1
  · exact Or.inl ⟨(p-1)/4,by omega,by omega⟩
  · exact Or.inr ⟨(p-7)/4,by omega,by omega⟩

theorem powers_top (p : ℕ) [Fact p.Prime] :
    (∑ x : ZMod p, x ^ (p-1)) = -1 := by
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have h : ∀ x : ZMod p, x ^ (p-1) = 1 - (if x=0 then 1 else 0) := by
    intro x
    by_cases e : x = 0
    · simp [e, zero_pow hp.ne']
    · simp [e, ZMod.pow_card_sub_one_eq_one e]
  simp_rw [h]
  rw [sum_sub_distrib]
  simp [ZMod.card]

theorem powers_low (d : ℕ) (hd : d < p-1) : (∑ x : ZMod p, x ^ d) = 0 :=
  FiniteField.sum_pow_lt_card_sub_one _ d (by simpa [ZMod.card] using hd)

/-- In the contraction calculation the i=0 term has already had
(p : ℕ)/p! cancelled over the rationals. The other factorials are units. -/
theorem contraction (a u : ZMod p) (c : ℕ → ZMod p) :
    ((a*u)^(p-1) / (Nat.factorial (p-1) : ZMod p) +
       ∑ i ∈ Icc 1 (p-1), (p : ZMod p) * c i / (Nat.factorial (p-i) : ZMod p)) -
        (a*u)^(p-1) / (Nat.factorial (p-1) : ZMod p) = 0 := by
  simp

theorem norm_four (a : ℕ) (ha : 0<a) (h : p-1 = 4*a) :
    (∑ x : ZMod p, (x^(p-1) - (x^2)^a) / (Nat.factorial (p-1) : ZMod p)) = 1 := by
  simp_rw [← pow_mul]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_sub_distrib, powers_top, powers_low (2*a) (by omega), ZMod.wilsons_lemma]
  simp

theorem norm_six (a : ℕ) (h : p-1 = 4*a+6) (c d : ZMod p) :
    (∑ x : ZMod p, (x^(p-1) - (x^2)^a * (c*x^2 + d*x^4)) /
                    (Nat.factorial (p-1) : ZMod p)) = 1 := by
  have h1 (x : ZMod p) : (x^2)^a * (c*x^2 + d*x^4) =
      c*x^(2*a+2) + d*x^(2*a+4) := by
    rw [← pow_mul, pow_add, pow_add]
    ring
  simp_rw [h1]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_sub_distrib, powers_top, sum_add_distrib, ← mul_sum, ← mul_sum,
    powers_low (2*a+2) (by omega), powers_low (2*a+4) (by omega), ZMod.wilsons_lemma]
  simp

#print axioms split_degree
#print axioms powers_top
#print axioms powers_low
#print axioms contraction
#print axioms norm_four
#print axioms norm_six
end Kourovka.«17.118».Uniform
