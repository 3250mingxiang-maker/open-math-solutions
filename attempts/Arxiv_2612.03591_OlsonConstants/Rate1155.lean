/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitRate

/-!
# A progression from loss at most 1.155 times the set size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε : ℝ}

set_option maxHeartbeats 4000000

theorem limit1155_0 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.058 0.35 1.155) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.7648 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.7648) (u := 0.672) (a := 0.4341)
    (v := 0.672) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.9097) (u := 0.258) (a := 0.6306)
    (v := 0.977) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem limit1155_1 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.044 0.5 1.155) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.602 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.602) (u := 0.796) (a := 0.3396)
    (v := 0.526) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.747) (u := 0.506) (a := 0.5081)
    (v := 0.787) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g3 := improve_expansion (z := 0.925) (u := 0.15) (a := 0.5501)
    (v := 0.852) data bad p g2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate1155 : Attainable 20 75 1155 := by
  intro G _ _ _ C Z data thick high quiet
  obtain ⟨ε,p|p⟩ := density_cases (r := 1.155) (y := 0.35) (e := 0.058) (f := 0.044)
    data thick high quiet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact limit1155_0 data p
  · exact limit1155_1 data p

#print axioms limit1155_0
#print axioms limit1155_1
#print axioms rate1155

end Arxiv.«2612.03591».Lift
