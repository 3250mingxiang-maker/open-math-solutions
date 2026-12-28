/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Trapezoid

/-!
# Two overlap tests at a variable rate
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {Z D : Finset G} {ε e y z t c d α a u r : ℝ}

structure RateTest (D Z : Finset G) (c ε e y r : ℝ) : Prop where
  nonempty : Z.Nonempty
  pos : 0 < c
  positive : 0 < ε
  limit : ε ≤ e
  rate : ε*Z.card = r*c
  upper : y < 1
  density : (Z.card : ℝ)/Fintype.card G ≤ y
  moves : ∀ x ∈ D, (boundary Z x : ℝ) ≤ ε*Z.card

theorem sharpened_peak (param : RateTest D Z c ε e y r)
    (grow : Expansion D c α d ε t)
    (speed : 0 ≤ α) (cost : 0 ≤ d) (ht : 0 ≤ t)
    (le : t ≤ z) (scale : z = 1-y*u) (hu : 0 ≤ u)
    (pass : r*((1-y)*a^2+y*(1-u)^2) < α*((z^3-(z-t)^3)/3-e*((1/2+d)*z^2+(z-t)^2/2))) :
    Peak Z a := by
  obtain ⟨k,hk,next⟩ := rounded_radius param.positive ht
  have step := mass_bound param.positive hk grow
  have low := square_saving (mul_nonneg speed param.pos.le) cost param.positive param.limit
    (ht.trans le) le next
  have pos : 0 < (Z.card : ℝ) := by exact_mod_cast card_pos.mpr param.nonempty
  refine layer_coefficient Z param.nonempty _ k (mul_nonneg param.positive.le pos.le)
    step param.moves param.upper hu param.density ?_
  rw [mul_div_cancel_right₀ _ pos.ne']
  have point (j : ℕ) : 1-(j : ℝ)*ε-y*u = z-j*ε := by rw [scale]; ring
  simp_rw [point]
  apply lt_of_mul_lt_mul_left _ param.positive.le
  refine lt_of_lt_of_le ?_ low
  rw [← mul_assoc,param.rate]
  linarith only [mul_lt_mul_of_pos_left pass param.pos]

theorem sharpened_finish (param : RateTest D Z c ε e y r)
    (grow : Expansion D c α d ε t)
    (speed : 0 ≤ α) (cost : 0 ≤ d) (ht : 0 ≤ t) (le : t ≤ 1)
    (pass : 2*r < α*(2*t-t^2-e*(2+2*d-t))) : False := by
  obtain ⟨k,hk,next⟩ := rounded_radius param.positive ht
  have step := mass_bound param.positive hk grow
  have low := linear_test (mul_nonneg speed param.pos.le) cost param.positive
    param.limit le hk next
  have loss (j : ℕ) (_ : j ≤ k) (g : G) (hg : g ∈ j • D) :
      (boundary Z g : ℝ) ≤ j*ε*Z.card := by
    rw [mul_assoc]
    exact word_boundary Z D param.moves j g hg
  have cap (ψ : AddChar G ℂ) (_ : ψ ≠ 0) :
      ‖∑ x ∈ Z, ψ x‖^2 ≤ (Z.card : ℝ)^2 * (1 : ℝ)^2 := by
    rw [one_pow,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [ψ.norm_apply] using norm_sum_le Z (fun x => ψ x)) 2
  have high := (layered_bounds Z param.nonempty _ _ k param.positive.le
    step loss param.upper (le_refl 0) param.density cap).1
  have result := low.trans (mul_le_mul_of_nonneg_left high
    (show 0 ≤ 2*ε from mul_nonneg (by norm_num) param.positive.le))
  rw [mul_assoc 2 ε,param.rate] at result
  linarith only [result,mul_lt_mul_of_pos_left pass param.pos]

#print axioms sharpened_peak
#print axioms sharpened_finish

end Arxiv.«2612.03591».Lift
