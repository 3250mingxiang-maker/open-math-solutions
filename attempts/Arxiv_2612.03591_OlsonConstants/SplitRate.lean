/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Improve

/-!
# Splitting the overlap estimate according to density
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open Threshold

def Attainable (T H R : ℕ) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C Z : Finset G},
    Shape C Z → T*C.card ≤ Z.card → H*C.card ≤ Fintype.card G →
    (∀ x ∈ directions C, 1000*boundary Z x ≤ R*C.card) → Progression C

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {r e f y : ℝ} {T H R : ℕ}

set_option maxHeartbeats 800000

theorem density_cases (data : Shape C Z) (thick : T*C.card ≤ Z.card)
    (high : H*C.card ≤ Fintype.card G)
    (quiet : ∀ x ∈ directions C, 1000*boundary Z x ≤ R*C.card)
    (scale : (R : ℝ) = 1000*r) (hr : 0 < r) (hy : 0 ≤ y) (top : y < 1)
    (he : 0 ≤ e) (hf : 0 ≤ f) (lo : r ≤ e*T) (hi : r ≤ f*y*H) :
    ∃ ε, RateTest (directions C) Z C.card ε e y r ∨
      RateTest (directions C) Z C.card ε f 0.5 r := by
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast data.positive
  have hb : 0 < (Z.card : ℝ) := by exact_mod_cast card_pos.mpr data.nonempty
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  let ε := r*C.card/(Z.card : ℝ)
  have eps : 0 < ε := by unfold ε; positivity
  have rate : ε*Z.card = r*C.card := div_mul_cancel₀ _ hb.ne'
  have moves (x : G) (hx : x ∈ directions C) : (boundary Z x : ℝ) ≤ ε*Z.card := by
    have h : 1000*(boundary Z x : ℝ) ≤ (R : ℝ)*C.card := by exact_mod_cast quiet _ hx
    rw [rate]
    rw [scale] at h
    linarith
  refine ⟨ε,?_⟩
  by_cases few : (Z.card : ℝ) ≤ y*Fintype.card G
  · left
    refine ⟨data.nonempty,hc,eps,?_,rate,top,(div_le_iff₀ hn).mpr few,moves⟩
    apply le_of_mul_le_mul_right _ hb
    rw [rate]
    have width : (T : ℝ)*C.card ≤ Z.card := by exact_mod_cast thick
    linarith only [mul_le_mul_of_nonneg_left width he,mul_le_mul_of_nonneg_right lo hc.le]
  · right
    refine ⟨data.nonempty,hc,eps,?_,rate,by norm_num,?_,moves⟩
    · apply le_of_mul_le_mul_right _ hb
      rw [rate]
      have order : (H : ℝ)*C.card ≤ Fintype.card G := by exact_mod_cast high
      linarith only [mul_le_mul_of_nonneg_left order (mul_nonneg hf hy),
        mul_le_mul_of_nonneg_right hi hc.le,mul_le_mul_of_nonneg_left (le_of_not_ge few) hf]
    · rw [div_le_iff₀ hn]
      have side : 2*(Z.card : ℝ) ≤ Fintype.card G := by exact_mod_cast data.side
      linarith

#print axioms density_cases

end Arxiv.«2612.03591».Lift
