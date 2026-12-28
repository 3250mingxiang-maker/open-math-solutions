/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import DensityWindows

/-!
# The first step and the boundary estimate for the selected density interval
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Lift
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {Z D : Finset G} {c b N r e y I : ℕ} {p : Parameters} {ε : ℝ}
  {lines : List Line}

def BallEstimate (D : Finset G) (c I : ℕ) : Prop :=
  ∀ j : ℕ, min (10000*Fintype.card G) (I*c*j) ≤ 10000*(j • D).card

set_option maxHeartbeats 1800000

theorem begin_climb (facts : RateTest D Z c ε (deci e) (deci y) (deci (10*r)))
    (balls : BallEstimate D c I) (slow : I ≤ 20*r) (side : 2*Z.card ≤ Fintype.card G) :
    Expansion D c (deci I) (deci 0) ε (deci 10000) := by
  intro j hj
  have le : (j : ℝ)*ε ≤ 1 := hj.trans (unit le_rfl)
  have bound := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) Z.card)
  rw [mul_assoc,facts.rate] at bound
  have high : 2*(Z.card : ℝ) ≤ Fintype.card G := by exact_mod_cast side
  have low : (I : ℝ) ≤ 20*r := by exact_mod_cast slow
  have left : (I : ℝ)*c*j ≤ 10000*Fintype.card G := by
    unfold deci at bound
    push_cast at bound
    linarith only [bound,high,mul_le_mul_of_nonneg_right low
      (show 0 ≤ (c : ℝ)*j by positivity)]
  have est := balls j
  rw [min_eq_right (by exact_mod_cast left : I*c*j ≤ 10000*Fintype.card G)] at est
  have wide : (I : ℝ)*c*j ≤ 10000*((j • D).card : ℝ) := by exact_mod_cast est
  unfold deci
  push_cast
  linarith only [wide]

theorem rate_facts (hz : Z.Nonempty) (hc : 0 < c) (hr : 0 < r)
    (yt : y ≤ 5000) (dens : 10000*Z.card ≤ y*Fintype.card G)
    (limit : 10*r*c ≤ e*Z.card)
    (quiet : ∀ x ∈ D, 1000*boundary Z x ≤ r*c) :
    ∃ ε, RateTest D Z c ε (deci e) (deci y) (deci (10*r)) := by
  have cp : 0 < (c : ℝ) := by exact_mod_cast hc
  have hb : 0 < (Z.card : ℝ) := by exact_mod_cast card_pos.mpr hz
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  let ε := deci (10*r)*c/(Z.card : ℝ)
  have eps : 0 < ε := by unfold ε deci; positivity
  have rate : ε*Z.card = deci (10*r)*c := div_mul_cancel₀ _ hb.ne'
  refine ⟨ε,hz,cp,eps,?_,rate,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hb
    rw [rate]
    have lim : 10*(r : ℝ)*c ≤ (e : ℝ)*Z.card := by exact_mod_cast limit
    unfold deci
    push_cast
    linarith only [lim]
  · exact lt_of_le_of_lt (monotone yt) (by norm_num [deci])
  · rw [div_le_iff₀ hn]
    have high : 10000*(Z.card : ℝ) ≤ (y : ℝ)*Fintype.card G := by exact_mod_cast dens
    unfold deci
    linarith only [high]
  · intro x hx
    have h : 1000*(boundary Z x : ℝ) ≤ (r : ℝ)*c := by exact_mod_cast quiet _ hx
    rw [rate]
    unfold deci
    push_cast
    linarith only [h]

theorem rates_force (good : lines.all (legal p) = true)
    (active : lookupRate lines b N c ≠ 0) (hc : 0 < c)
    (hz : Z.Nonempty) (size : b ≤ Z.card) (order : N ≤ Fintype.card G)
    (side : 2*Z.card ≤ Fintype.card G)
    (quiet : ∀ x ∈ D, 1000*boundary Z x ≤ lookupRate lines b N c*c)
    (balls : BallEstimate D c p.I) (answer : Response p D Z c) : False := by
  obtain ⟨line,valid,fit,eq⟩ := lookup_valid good active
  rw [eq] at quiet
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨w,yt,dens,limit,go⟩ :=
    find_cell valid.2 fit size order (by have := card_pos.mpr hz; omega) side
  obtain ⟨ε,facts⟩ := rate_facts hz hc valid.1.1 yt dens limit quiet
  exact no_climb answer facts (begin_climb facts balls valid.1.2 side) go

#print axioms begin_climb
#print axioms rate_facts
#print axioms rates_force

end Arxiv.«2612.03591».Rates
