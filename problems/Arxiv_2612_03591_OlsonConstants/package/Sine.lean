/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Spectrum

/-!
# Exact phase estimates

These are the bounds from the floating-point-free checks of the word
radius. The seventh degree lower approximation is proved by comparing
derivatives on the whole nonnegative ray.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

open Real

private theorem positive_change {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ f 0)
    (step : ∀ y : ℝ, 0 ≤ y → ∃ d, HasDerivAt f d y ∧ 0 ≤ d) :
    0 ≤ f x := by
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro y hy
      obtain ⟨d,hd,_⟩ := step y hy
      exact hd.continuousAt.continuousWithinAt
    · intro y hy
      obtain ⟨d,hd,_⟩ := step y (interior_subset hy)
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      obtain ⟨d,hd,h⟩ := step y (interior_subset hy)
      rwa [hd.deriv]
  exact hz.trans (mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

theorem upper_four {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  refine positive_change (f := fun y => 1-y^2/2+y^4/24-cos y) hx (by norm_num) ?_
  intro y hy
  have D₂ := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
  have D₄ := D₂.add ((hasDerivAt_pow 4 y).div_const 24)
  refine ⟨_,D₄.sub (hasDerivAt_cos y),?_⟩
  norm_num
  linarith [sin_ge_sub_cube hy]

theorem upper_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  refine positive_change (f := fun y => y-y^3/6+y^5/120-sin y) hx (by norm_num) ?_
  intro y hy
  have D₃ := (hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)
  have D₅ := D₃.add ((hasDerivAt_pow 5 y).div_const 120)
  refine ⟨_,D₅.sub (hasDerivAt_sin y),?_⟩
  norm_num
  linarith [upper_four hy]

theorem lower_six {x : ℝ} (hx : 0 ≤ x) : 1-x^2/2+x^4/24-x^6/720 ≤ cos x := by
  apply sub_nonneg.mp
  refine positive_change (f := fun y => cos y-(1-y^2/2+y^4/24-y^6/720)) hx (by norm_num) ?_
  intro y hy
  have D₂ := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
  have D₄ := D₂.add ((hasDerivAt_pow 4 y).div_const 24)
  have D₆ := D₄.sub ((hasDerivAt_pow 6 y).div_const 720)
  refine ⟨_,(hasDerivAt_cos y).sub D₆,?_⟩
  norm_num
  linarith [upper_five hy]

noncomputable def seventh (x : ℝ) := x-x^3/6+x^5/120-x^7/5040

theorem lower_seven {x : ℝ} (hx : 0 ≤ x) : seventh x ≤ sin x := by
  apply sub_nonneg.mp
  refine positive_change (f := fun y => sin y-seventh y) hx (by norm_num [seventh]) ?_
  intro y hy
  have D₃ := (hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)
  have D₅ := D₃.add ((hasDerivAt_pow 5 y).div_const 120)
  have D₇ := D₅.sub ((hasDerivAt_pow 7 y).div_const 5040)
  refine ⟨_,(hasDerivAt_sin y).sub D₇,?_⟩
  norm_num
  linarith [lower_six hy]

theorem abs_phase {u : ℝ} : sin (π*|u|) ≤ |sin (π*u)| := by
  rcases abs_choice u with h|h
  · rw [h]
    exact le_abs_self _
  · rw [h,mul_neg,sin_neg]
    exact neg_le_abs _

theorem phase_mono {v u : ℝ} (hv : 0 ≤ v) (hu : |u| ≤ 1/2) (h : v ≤ π*|u|) :
    sin v ≤ |sin (π*u)| := by
  refine le_trans (sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ h) abs_phase
  · linarith [pi_pos]
  · nlinarith [pi_pos]

/-- The rational lower bound in the finite, discrete tests. -/
theorem seventh_phase {s u : ℝ} (hs : 0 ≤ s) (h : s ≤ |u|) (hu : |u| ≤ 1/2) :
    seventh (3.141592*s) ≤ |sin (π*u)| := by
  have hv : 0 ≤ 3.141592*s := by positivity
  exact (lower_seven hv).trans (phase_mono hv hu
    (mul_le_mul pi_gt_d6.le h hs pi_pos.le))

theorem discrete_phase {s u μ δ : ℝ} (hs : 0 ≤ s) (hu : |u| ≤ 1/2)
    (hp : 0 ≤ seventh (3.141592*s)) (hm : 0 ≤ μ)
    (test : δ^2 < μ * seventh (3.141592*s)^2)
    (d : μ * |sin (π*u)|^2 ≤ δ^2) :
    |u| < s := by
  by_contra! h
  exact test.not_ge ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (seventh_phase hs h hu) 2) hm).trans d)

/-- The simpler small-angle bound used in the unconditional threshold. -/
theorem small_phase {u e a : ℝ} (hu : |u| ≤ 1/2) (ha : 0 < a) (he : 0 < e)
    (h : e ≤ 0.26*a) (d : |sin (π*u)| * a ≤ e) : 3.1*a*|u| < e := by
  have hi : |sin (π*u)| ≤ 0.26 := le_of_mul_le_mul_right (d.trans h) ha
  have hθ : π*|u| < 0.27 := by
    by_contra! ht
    have hb := (sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 0.27)).trans
      ((phase_mono (by norm_num) hu ht).trans hi)
    norm_num at hb
  rcases (abs_nonneg u).eq_or_lt with z|p
  · rwa [← z,mul_zero]
  have pθ := mul_pos pi_pos p
  have h₁ := mul_lt_mul_of_pos_right pi_gt_d2 p
  have h₂ : (π*|u|)^3 ≤ 0.27^2 * (π*|u|) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pθ.le hθ.le 2) pθ.le
  have h₃ := (sin_ge_sub_cube pθ.le).trans abs_phase
  have h₄ : 3.1*|u| < |sin (π*u)| := by linarith
  rw [mul_right_comm]
  exact (mul_lt_mul_of_pos_right h₄ ha).trans_le d

#print axioms positive_change
#print axioms upper_four
#print axioms upper_five
#print axioms lower_six
#print axioms lower_seven
#print axioms abs_phase
#print axioms phase_mono
#print axioms seventh_phase
#print axioms discrete_phase
#print axioms small_phase

end Arxiv.«2612.03591».Moment
