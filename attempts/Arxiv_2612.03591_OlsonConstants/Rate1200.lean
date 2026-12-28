/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitRate

/-!
# A progression from loss at most 1.2 times the set size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε : ℝ}

set_option maxHeartbeats 4000000

theorem limit1200_0 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.04 0.4 1.2) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.7112 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.7112) (u := 0.722) (a := 0.4024)
    (v := 0.623) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.8688) (u := 0.328) (a := 0.6043)
    (v := 0.936) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g3 := improve_expansion (z := 0.9936) (u := 0.016) (a := 0.6347)
    (v := 0.983) data bad p g2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem limit1200_1 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.03 0.5 1.2) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.6 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.6) (u := 0.8) (a := 0.3397)
    (v := 0.526) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.753) (u := 0.494) (a := 0.5217)
    (v := 0.808) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g3 := improve_expansion (z := 0.933) (u := 0.134) (a := 0.5609)
    (v := 0.869) data bad p g2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate1200 : Attainable 30 100 1200 := by
  intro G _ _ _ C Z data thick high quiet
  obtain ⟨ε,p|p⟩ := density_cases (r := 1.2) (y := 0.4) (e := 0.04) (f := 0.03)
    data thick high quiet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact limit1200_0 data p
  · exact limit1200_1 data p

#print axioms limit1200_0
#print axioms limit1200_1
#print axioms rate1200

end Arxiv.«2612.03591».Lift
