/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitRate

/-!
# A progression from loss at most 1.1 times the set size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε : ℝ}

set_option maxHeartbeats 4000000

theorem limit1100_0 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.079 0.33 1.1) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.78682 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.78682) (u := 0.646) (a := 0.4475)
    (v := 0.693) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.9208) (u := 0.24) (a := 0.6275)
    (v := 0.972) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem limit1100_1 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.061 0.5 1.1) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.605 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.605) (u := 0.79) (a := 0.3396)
    (v := 0.526) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.739) (u := 0.522) (a := 0.4899)
    (v := 0.759) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g3 := improve_expansion (z := 0.909) (u := 0.182) (a := 0.5342)
    (v := 0.828) data bad p g2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate1100 : Attainable 14 55 1100 := by
  intro G _ _ _ C Z data thick high quiet
  obtain ⟨ε,p|p⟩ := density_cases (r := 1.1) (y := 0.33) (e := 0.079) (f := 0.061)
    data thick high quiet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact limit1100_0 data p
  · exact limit1100_1 data p

#print axioms limit1100_0
#print axioms limit1100_1
#print axioms rate1100

end Arxiv.«2612.03591».Lift
