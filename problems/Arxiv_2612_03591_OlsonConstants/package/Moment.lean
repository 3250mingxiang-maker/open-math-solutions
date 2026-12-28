/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Deletion

/-!
# Truncating an autocorrelation function

An algebraic form of the uniform variance estimate in Section 7 of
descent.md. The actual mean is u. The bound y on the mean and the test
level p = y * t are fixed before u is known.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

open Finset

/-- The pointwise inequality underlying the uniform estimate. -/
theorem trunc_square {z r u y t : ℝ} (hz : z ≤ r) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : 0 ≤ u) (huy : u ≤ y) (hy : y ≤ 1) (ht : 0 ≤ t) :
    (1-u) * (max (z-y*t) 0)^2 ≤ (1-y) * (r-u*t)^2 + (y-u) * r * (1-t)^2 := by
  have hy0 := hu.trans huy
  have h1 := sub_nonneg.mpr hy
  have h2 := sub_nonneg.mpr huy
  have h3 := sub_nonneg.mpr (huy.trans hy)
  have h4 := sub_nonneg.mpr hr1
  by_cases h : y*t ≤ z
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hzr : y*t ≤ r := h.trans hz
    have e : 0 ≤ (1-r)*(r-t^2) + t^2*(1-y)*(1-u) := by
      by_cases g : t^2 ≤ r
      · exact add_nonneg (mul_nonneg h4 (sub_nonneg.mpr g)) (by positivity)
      · have h5 : 0 ≤ 1+t^2-r-y*t := by linarith
        have e1 := mul_nonneg (sub_nonneg.mpr hzr) h5
        have e2 : 0 ≤ y*t*(1-t)^2 := by positivity
        have e3 : 0 ≤ t^2*(1-y)*(y-u) := by positivity
        linear_combination e1 + e2 + e3
    calc
      _ ≤ (1-u)*(r-y*t)^2 := by
        gcongr
      _ ≤ _ := by
        linear_combination mul_nonneg h2 e
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    simpa using (show 0 ≤ (1-y) * (r-u*t)^2 + (y-u) * r * (1-t)^2 by positivity)

variable {ι : Type*}

theorem shift_variance (s : Finset ι) (r : ι → ℝ) (u t : ℝ)
    (mean : ∑ i ∈ s, r i = s.card * u) :
    (∑ i ∈ s, (r i-u*t)^2) = (∑ i ∈ s, (r i-u)^2) + s.card * u^2 * (1-t)^2 := by
  have point (i : ι) : (r i-u*t)^2 =
      (r i-u)^2 + 2*u*(1-t)*(r i-u) + u^2*(1-t)^2 := by ring
  simp_rw [point]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, mean]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- One can bound the centered variance at the true mean u and use the
    resulting estimate at an upper bound y, on any pointwise lower bounds z. -/
theorem uniform_variance (s : Finset ι) (z r : ι → ℝ) {u y t a : ℝ}
    (hu : 0 ≤ u) (huy : u ≤ y) (hy : y < 1) (ht : 0 ≤ t)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) (hz : ∀ i ∈ s, z i ≤ r i)
    (mean : ∑ i ∈ s, r i = s.card * u)
    (variance : ∑ i ∈ s, (r i-u)^2 ≤ s.card * u * (1-u) * a^2) :
    (∑ i ∈ s, (max (z i-y*t) 0)^2) ≤
        s.card * u * ((1-y)*a^2 + y*(1-t)^2) := by
  have h := sum_le_sum (s := s) fun i hi =>
    trunc_square (hz i hi) (hr i hi).1 (hr i hi).2 hu huy hy.le ht
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, mean,
    shift_variance s r u t mean] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (huy.trans_lt hy))
  refine h.trans ?_
  linear_combination (1-y) * variance

#print axioms trunc_square
#print axioms shift_variance
#print axioms uniform_variance

end Arxiv.«2612.03591».Moment
