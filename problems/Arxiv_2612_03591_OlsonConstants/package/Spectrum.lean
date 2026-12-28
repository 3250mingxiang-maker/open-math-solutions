/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Autocorrelation

/-!
# A character with small phases

Exceeding the discrete second moment threshold forces a nonprincipal
character of large modulus. Differencing along a direction controls
the sine of half the phase on that direction.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

open Finset Support

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem discrete_first (X : Finset G) (z : G → ℝ) (hx : X.Nonempty)
    (lower : ∀ g, z g ≤ (overlap X g : ℝ) / X.card) :
    ∑ g, z g ≤ X.card := by
  have hb : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
  refine (sum_le_sum (fun i (_ : i ∈ univ) => lower i)).trans ?_
  rw [← sum_div, total_overlap_eq, sq, mul_div_cancel_right₀ _ hb.ne']

theorem difference_bound (X : Finset G) (ψ : AddChar G ℂ) (g : G) :
    ‖ψ g-1‖ * ‖∑ x ∈ X, ψ x‖ ≤ 2 * (boundary X g : ℝ) := by
  have shift_sum : ∑ x ∈ shift X g, ψ x = ψ g * ∑ x ∈ X, ψ x := by
    rw [shift, sum_image (add_right_injective g).injOn, mul_sum]
    exact sum_congr rfl fun x _ => ψ.map_add_eq_mul g x
  have piece (A B : Finset G) :
      (∑ x ∈ A \ B, ψ x) + ∑ x ∈ A ∩ B, ψ x = ∑ x ∈ A, ψ x := by
    rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
  have cap (A : Finset G) : ‖∑ x ∈ A, ψ x‖ ≤ (A.card : ℝ) := by
    simpa [ψ.norm_apply] using norm_sum_le A (fun x => ψ x)
  have size : (X \ shift X g).card = boundary X g := by
    have eq := boundary_inter X g
    have eq' := card_sdiff_add_card_inter X (shift X g)
    omega
  rw [← norm_mul, sub_mul, one_mul, ← shift_sum, ← piece (shift X g) X, ← piece X (shift X g),
    inter_comm (shift X g) X, add_sub_add_right_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (cap _) (cap _)).trans ?_)
  rw [size, two_mul]
  exact le_rfl

theorem sine_bound (X : Finset G) (ψ : AddChar G ℂ) (g : G) {t : ℝ}
    (h : ψ g = Complex.exp (Complex.I * ((2*t : ℝ) : ℂ))) :
    |Real.sin t| * ‖∑ x ∈ X, ψ x‖ ≤ boundary X g := by
  have d := difference_bound X ψ g
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc] at d
  exact le_of_mul_le_mul_left d (by norm_num)

theorem large_coefficient (X : Finset G) (z : G → ℝ) (hx : X.Nonempty)
    {a y t : ℝ} (hy : y < 1) (ht : 0 ≤ t)
    (density : (X.card : ℝ)/Fintype.card G ≤ y)
    (lower : ∀ g, z g ≤ (overlap X g : ℝ) / X.card)
    (test : (X.card : ℝ) * ((1-y)*a^2 + y*(1-t)^2) <
      ∑ g, (max (z g-y*t) 0)^2) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ X.card * a < ‖∑ x ∈ X, ψ x‖ := by
  by_contra! bad
  apply test.not_ge
  refine discrete_second X z hx hy ht density lower ?_
  intro ψ hψ
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bad ψ hψ) 2

/-- If the measured directions move at most D points out of X, all
    phases on them obey one bound for one and the same character. -/
theorem phase_witness (X : Finset G) (z : G → ℝ) (hx : X.Nonempty)
    {a y t : ℝ} (hy : y < 1) (ht : 0 ≤ t)
    (density : (X.card : ℝ)/Fintype.card G ≤ y)
    (lower : ∀ g, z g ≤ (overlap X g : ℝ) / X.card)
    (test : (X.card : ℝ) * ((1-y)*a^2 + y*(1-t)^2) <
      ∑ g, (max (z g-y*t) 0)^2)
    (S : Finset G) (D : ℕ) (step : ∀ g ∈ S, boundary X g ≤ D) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ ∀ g ∈ S, ∀ θ : ℝ,
      ψ g = Complex.exp (Complex.I * ((2*θ : ℝ) : ℂ)) →
        |Real.sin θ| * (X.card * a) ≤ D := by
  obtain ⟨ψ,hψ,large⟩ := large_coefficient X z hx hy ht density lower test
  refine ⟨ψ,hψ,fun g hg θ eq => ?_⟩
  exact (mul_le_mul_of_nonneg_left large.le (abs_nonneg _)).trans
    ((sine_bound X ψ g eq).trans (by exact_mod_cast step g hg))

#print axioms discrete_first
#print axioms difference_bound
#print axioms sine_bound
#print axioms large_coefficient
#print axioms phase_witness

end Arxiv.«2612.03591».Moment
