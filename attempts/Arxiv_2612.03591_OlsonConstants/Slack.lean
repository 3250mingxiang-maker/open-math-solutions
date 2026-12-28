/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Moment

/-!
# Substituting the support budget

Let b be the smaller side computed at the budget, B the actual size, δ
the nominal loss bound, Δ the actual maximum loss, and t the unused
budget. For B ≥ b put u = (B-b)/b, r = δ/b and a = Δ/B. The estimates
compare normalized contributions after multiplying through by B, so
the factor on the nominal side is 1+u. See descent.md, Section 7.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

/-- On either side of the nominal size the fractional loss cannot increase. -/
theorem loss_ratio {b B δ Δ t : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hcut : δ ≤ b) (ht : 0 ≤ t)
    (hsize : b-t ≤ B) (hloss : Δ+t ≤ δ) : Δ/B ≤ δ/b := by
  rw [div_le_div_iff₀ hB hb]
  linear_combination b * hloss + δ * hsize + t * hcut

/-- When B is larger one gains an extra amount to compensate for the
    normalization by B instead of b. -/
theorem loss_fraction {b B δ Δ t : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hsize : B-b ≤ t) (hloss : Δ+t ≤ δ) :
    Δ/B + (1+Δ/B)*((B-b)/b) ≤ δ/b := by
  have he : Δ/B + (1+Δ/B)*((B-b)/b) = (Δ+(B-b))/b := by
    field_simp
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

/-- Compare the positive parts for one word of length at least one. -/
theorem word_first {u a r w j : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hr : a + (1+a)*u ≤ r) (hw : w ≤ 1) (hj : 1 ≤ j) :
    (1+u)*max (w-j*r) 0 ≤ max (w-j*a) 0 := by
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ a + (1+a)*u).trans hr
  have hj0 : 0 ≤ j := by linarith
  by_cases h : 0 ≤ w-j*r
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_left _ _)
    have he : u ≤ j*(r-a) := by
      have h₁ : u ≤ r-a := by nlinarith [mul_nonneg ha hu]
      exact h₁.trans (le_mul_of_one_le_left (hu.trans h₁) hj)
    have h₂ : u*(w-j*r) ≤ u := mul_le_of_le_one_right hu
      ((sub_le_self _ (mul_nonneg hj0 hr0)).trans hw)
    linarith
  · rw [max_eq_right (le_of_not_ge h), mul_zero]
    exact le_max_right _ _

theorem word_second {u a r w j : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hr : a + (1+a)*u ≤ r) (hw : w ≤ 1) (hj : 1 ≤ j) :
    (1+u)*(max (w-j*r) 0)^2 ≤ (max (w-j*a) 0)^2 := by
  have h := word_first hu ha hr hw hj
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at hs
  exact (mul_le_mul_of_nonneg_right (by nlinarith : 1+u ≤ (1+u)^2) (sq_nonneg _)).trans hs

/-- A sufficient condition for keeping the weight 1 on the initial d words.
    There are q additional words at distance one. -/
theorem retain_first {u a r d q : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hr : a + (1+a)*u ≤ r) (hq : 0 ≤ q) (hpay : d ≤ q*r) :
    (1+u)*(d+q*(1-r)) ≤ d+q*(1-a) := by
  have h := mul_nonneg (mul_nonneg hu hq) ha
  linear_combination q * hr + u * hpay + h

/-- Retaining the first d words for the square moment needs no derivative.
    In use, w = 1-p and w-r ≥ 1/6. -/
theorem retain_second {u a r d q w : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hr : a + (1+a)*u ≤ r) (hq : 0 ≤ q) (hpay : d ≤ q/2)
    (hcut : r ≤ 1/3) (hw : 1/2 ≤ w) (hw1 : w ≤ 1) :
    (1+u)*(d*w^2 + q*(w-r)^2) ≤ d*w^2 + q*(w-a)^2 := by
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ a + (1+a)*u).trans hr
  have gap : u ≤ r-a := by nlinarith [mul_nonneg ha hu]
  have w0 : 0 ≤ w-r := by linarith
  have w1 : w-r ≤ 1 := by linarith
  have cost : w^2/2 ≤ w-r := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hw1)]
  have h₁ : 2*u*(w-r) ≤ (w-a)^2 - (w-r)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right gap w0, sq_nonneg (r-a)]
  have h₂ : w^2/2 ≤ 2*(w-r)-(w-r)^2 := by nlinarith
  linear_combination q * h₁ + (u*q) * h₂ + (u*w^2) * hpay

#print axioms loss_ratio
#print axioms loss_fraction
#print axioms word_first
#print axioms word_second
#print axioms retain_first
#print axioms retain_second

end Arxiv.«2612.03591».Moment
