/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Word

/-!
# A uniform loss bound

Prove the two rational tests in growth.py before rounding. The unknown
size b can lie arbitrarily far above the known lower bound b₀. The second
test is useful when even the first ball reaches 2b₀.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

open Finset Support
open scoped Pointwise

theorem piece_minimum {b d k C : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hk : 0 < k)
    (h : b^2 ≤ d*(2*k*b-C)) : C/k^2 ≤ d := by
  have hdp : 0 < d := by
    by_contra! bad
    rw [le_antisymm bad hd, zero_mul] at h
    exact (sq_pos_of_pos hb).not_ge h
  rw [div_le_iff₀ (sq_pos_of_pos hk)]
  apply le_of_mul_le_mul_left _ hdp
  linear_combination h + sq_nonneg (b-k*d)

theorem piece_endpoint {b b₀ d k C : ℝ} (hb : 0 < b₀) (hp : b₀ ≤ b) (hk : 0 < k)
    (hc : C ≤ k*b₀) (h : b^2 ≤ d*(2*k*b-C)) :
    b₀^2/(2*k*b₀-C) ≤ d := by
  have h₁ : 0 < 2*k*b₀-C := by nlinarith
  have h₂ : 0 < 2*k*b-C := by nlinarith
  rw [div_le_iff₀ h₁]
  apply le_of_mul_le_mul_right _ h₂
  have h₃ : 0 ≤ (b-b₀)*(k*b₀*(b-b₀)+(k*b₀-C)*(b+b₀)) := by
    have := sub_nonneg.mpr hp
    have := sub_nonneg.mpr hc
    have := hb.trans_le hp
    positivity
  linear_combination (2*k*b₀-C) * h + h₃

noncomputable def pieceMin (x v : ℝ) (j : ℕ) : ℝ :=
  intercept x v j / (j+1 : ℝ)^2

theorem minima_mono {x v : ℝ} (hx : v+1 ≤ x) (hv : 2*x ≤ 3*v) :
    Monotone (pieceMin x v) := by
  intro i j hij
  unfold pieceMin intercept
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : 0 ≤ 3*v/2-x := by linarith
  have h₂ : 0 ≤ x-v-1 := by linarith
  have h₃ : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
  have h : 0 ≤ ((j : ℝ)-i) * ((3*v/2-x)*(i+1)*(j+1) + (x-v-1)*(i+j+2)) := by
    positivity
  linear_combination h

/-- Rate on the current piece, or the minimum of the following one. -/
noncomputable def rate (b₀ x v : ℝ) (j : ℕ) : ℝ :=
  min (if (j+1 : ℝ)*b₀ < intercept x v j then pieceMin x v j
       else b₀^2 / (2*(j+1 : ℝ)*b₀ - intercept x v j)) (pieceMin x v (j+1))

theorem rate_bound {b b₀ d x v : ℝ} {i j : ℕ}
    (hb : 0 < b₀) (hp : b₀ ≤ b) (hd : 0 ≤ d)
    (hx : v+1 ≤ x) (hv : 2*x ≤ 3*v) (hij : i ≤ j)
    (h : b^2 ≤ d * (2*(j+1 : ℝ)*b-intercept x v j)) : rate b₀ x v i ≤ d := by
  have hm : pieceMin x v j ≤ d := piece_minimum (hb.trans_le hp) hd (by positivity) h
  unfold rate
  rcases hij.eq_or_lt with rfl | hlt
  · apply min_le_of_left_le
    split
    · exact hm
    · next hi => exact piece_endpoint hb hp (by positivity) (le_of_not_gt hi) h
  · exact min_le_of_right_le ((minima_mono hx hv (Nat.succ_le_of_lt hlt)).trans hm)

/-- An alternative bound when the known smaller side fits inside half
    the nominal number of directions. -/
noncomputable def initialRate (b₀ x : ℝ) : ℝ := min ((x+1)/4) (b₀-b₀*(b₀-1)/(x-1))

theorem initial_bound {b b₀ d x v : ℝ} {j : ℕ}
    (hb : 0 < b₀) (hp : b₀ ≤ b) (hd : 0 ≤ d)
    (hx : v+1 ≤ x) (hv : 2*x ≤ 3*v) (hx1 : 1 < x)
    (last : 2*b ≤ x+j*v) (short : (x-1)*(b-d) ≤ b*(b-1))
    (h : b^2 ≤ d * (2*(j+1 : ℝ)*b-intercept x v j)) : initialRate b₀ x ≤ d := by
  unfold initialRate
  by_cases hfit : 2*b ≤ x
  · apply min_le_of_right_le
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (sub_pos.mpr hx1)]
    have z := mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ x-b-b₀ by linarith)
    linear_combination short + z
  · have hj : 1 ≤ j := by
      by_contra! hj
      have : j = 0 := by omega
      subst j
      simp at last
      exact hfit last
    have hm : pieceMin x v j ≤ d := piece_minimum (hb.trans_le hp) hd (by positivity) h
    have h₁ := (minima_mono hx hv hj).trans hm
    apply min_le_of_left_le
    have e : pieceMin x v 1 = (x+1)/4 := by
      simp only [pieceMin,intercept,Nat.cast_one]
      ring
    rwa [← e]

#print axioms piece_minimum
#print axioms piece_endpoint
#print axioms minima_mono
#print axioms rate_bound
#print axioms initial_bound


theorem choose_piece (b x v : ℝ) (hv : 0 < v) :
    ∃ j : ℕ, 2*b ≤ x+j*v ∧ ∀ i : ℕ, i < j → x+i*v ≤ 2*b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*b-x)/v)
  rw [div_lt_iff₀ hv] at hn
  have h : ∃ j : ℕ, 2*b ≤ x+j*v := ⟨n, by linarith⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hi => (lt_of_not_ge (Nat.find_min h hi)).le⟩

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem first_ball (X D : Finset G) (hz : (0 : G) ∈ D) {b d x : ℝ}
    (hb : 1 ≤ b) (card : (X.card : ℝ) = b) (hx : 1 ≤ x) (hD : x ≤ D.card)
    (step : ∀ g ∈ D, (boundary X g : ℝ) ≤ d) :
    (x-1)*(b-d) ≤ b*(b-1) := by
  by_cases hd : d ≤ b
  · let E := D.erase 0
    have he : (E.card : ℝ)+1 = D.card := by
      exact_mod_cast card_erase_add_one hz
    have hX : 1 ≤ X.card := by exact_mod_cast (hb.trans_eq card.symm)
    have h : (E.card : ℝ)*X.card ≤
        (∑ g ∈ E, (boundary X g : ℝ)) + (X.card : ℝ) * ((X.card-1 : ℕ) : ℝ) := by
      exact_mod_cast boundary_average X E (notMem_erase _ _)
    rw [Nat.cast_sub hX, Nat.cast_one, card] at h
    have hsum := sum_le_card_nsmul E (fun g => (boundary X g : ℝ)) d
      (fun g hg => step g (mem_erase.mp hg).2)
    rw [nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_right (show x-1 ≤ (E.card : ℝ) by linarith)
      (sub_nonneg.mpr hd)
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (by linarith)).trans
      (mul_nonneg (by linarith) (sub_nonneg.mpr hb))

/-- The ceiling calculation with unknown smaller-side size. The hypotheses
    are a bound at each word radius and a uniform one-step boundary bound. -/
theorem rounded_step [Fintype G] (X D : Finset G) (hz : (0 : G) ∈ D)
    {b₀ x v : ℝ} (d : ℕ) (hb : 1 ≤ b₀) (hX : b₀ ≤ X.card)
    (hx : v+1 ≤ x) (hv : 2*x ≤ 3*v) (hpos : 0 < v) (hD : x ≤ D.card)
    (step : ∀ g ∈ D, boundary X g ≤ d)
    (growth : ∀ i : ℕ, min (2*(X.card : ℝ)) (x+i*v) ≤ ((i+1) • D).card) :
    ⌈rate b₀ x v ⌈(2*b₀-x)/v⌉₊⌉₊ ≤ d ∧ ⌈initialRate b₀ x⌉₊ ≤ d := by
  have hx1 : 1 < x := by linarith
  have hd : 0 ≤ (d : ℝ) := by positivity
  have hb0 : 0 < b₀ := by linarith
  have loss (g : G) (hg : g ∈ D) : (boundary X g : ℝ) ≤ d := by exact_mod_cast step g hg
  obtain ⟨j,stop,before⟩ := choose_piece X.card x v hpos
  have le : ⌈(2*b₀-x)/v⌉₊ ≤ j := Nat.ceil_le.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  have h := word_piece X D j rfl (hb.trans hX) hx1.le hpos.le hd loss (fun i _ => growth i)
    before stop
  have avg := first_ball X D hz (hb.trans hX) rfl hx1.le hD loss
  exact ⟨Nat.ceil_le.mpr (rate_bound hb0 hX hd hx hv le h),
    Nat.ceil_le.mpr (initial_bound hb0 hX hd hx hv hx1 stop avg h)⟩

#print axioms choose_piece
#print axioms first_ball
#print axioms rounded_step

end Arxiv.«2612.03591».Moment
