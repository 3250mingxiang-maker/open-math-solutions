/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FourierTests

/-!
# One parameter choice below density 0.29 and one above it
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise
open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {m : ℕ} {ε e y t : ℝ}

theorem first_expansion (data : Shape C Z)
    (param : Parameters (directions C) Z C.card ε e y) (bound : t ≤ 1) :
    Expansion (directions C) C.card 1.4 0 ε t := by
  intro j hj
  let D := directions C
  have le : 7*(C.card : ℝ)*j ≤ 5*Fintype.card G := by
    have h := mul_le_mul_of_nonneg_right (hj.trans bound) (Nat.cast_nonneg (α := ℝ) Z.card)
    rw [mul_assoc,param.rate] at h
    have side : 2*(Z.card : ℝ) ≤ Fintype.card G := by exact_mod_cast data.side
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C.card) (Nat.cast_nonneg (α := ℝ) j)]
  cases j with
  | zero => simp
  | succ j =>
    have estimate : min (5*(Fintype.card G : ℝ)) (7*(C.card : ℝ)*(j+1 : ℕ)) ≤
        5*(((j+1) • D).card : ℝ) := by exact_mod_cast data.balls j
    rw [min_eq_right le] at estimate
    change _ ≤ (((j+1) • D).card : ℝ)
    linarith

theorem common_parameters (data : Shape C Z)
    (thick : 24*C.card ≤ Z.card) (high : 145*C.card ≤ Fintype.card G)
    (quiet : ∀ x ∈ directions C, 40*boundary Z x ≤ 47*C.card) :
    ∃ ε : ℝ, Parameters (directions C) Z C.card ε 0.049 0.29 ∨
      Parameters (directions C) Z C.card ε 0.028 0.5 := by
  have low := data.positive
  have h2 := data.side
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
  have hz : 0 < Z.card := by omega
  have hb : 0 < (Z.card : ℝ) := by exact_mod_cast hz
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  let ε := 1.175*C.card/(Z.card : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have rate : ε*Z.card = 1.175*C.card := div_mul_cancel₀ _ hb.ne'
  have moves (x : G) (hx : x ∈ directions C) : (boundary Z x : ℝ) ≤ ε*Z.card := by
    have h : 40*(boundary Z x : ℝ) ≤ 47*C.card := by exact_mod_cast quiet _ hx
    rw [rate]
    linarith
  refine ⟨ε,?_⟩
  by_cases few : 100*Z.card ≤ 29*Fintype.card G
  · left
    refine ⟨card_pos.mp hz,hc,he,?_,rate,by norm_num,?_,moves⟩
    · apply le_of_mul_le_mul_right _ hb
      rw [rate]
      have : 1175*(C.card : ℝ) ≤ 49*Z.card := by
        exact_mod_cast (show 1175*C.card ≤ 49*Z.card by omega)
      linarith
    · rw [div_le_iff₀ hn]
      have : 100*(Z.card : ℝ) ≤ 29*Fintype.card G := by exact_mod_cast few
      linarith
  · right
    refine ⟨card_pos.mp hz,hc,he,?_,rate,by norm_num,?_,moves⟩
    · apply le_of_mul_le_mul_right _ hb
      rw [rate]
      have : 1175*(C.card : ℝ) ≤ 28*Z.card := by
        exact_mod_cast (show 1175*C.card ≤ 28*Z.card by omega)
      linarith
    · rw [div_le_iff₀ hn]
      have : 2*(Z.card : ℝ) ≤ Fintype.card G := by exact_mod_cast h2
      linarith

theorem choose_parameters (data : Window m C Z) :
    ∃ ε : ℝ, Parameters (directions C) Z C.card ε 0.049 0.29 ∨
      Parameters (directions C) Z C.card ε 0.028 0.5 := by
  have large := data.large
  have low := data.lower
  have top := data.upper
  have high := data.order
  have h1 := data.thick
  refine common_parameters (window_shape data) ?_ ?_ data.moves
  · nlinarith [Nat.mul_le_mul_right m large]
  · nlinarith [Nat.mul_le_mul_right m large]

#print axioms common_parameters
#print axioms first_expansion
#print axioms choose_parameters

end Arxiv.«2612.03591».Lift
