/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitRate

/-!
# A progression from loss at most 1.02 times the set size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε : ℝ}

set_option maxHeartbeats 4000000

theorem limit1020_0 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.114 0.28 1.02) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.83592 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.83592) (u := 0.586) (a := 0.4781)
    (v := 0.741) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.944) (u := 0.2) (a := 0.6268)
    (v := 0.971) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem limit1020_1 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.073 0.5 1.02) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.614 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.614) (u := 0.772) (a := 0.3493)
    (v := 0.541) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.764) (u := 0.472) (a := 0.4999)
    (v := 0.774) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate1020 : Attainable 9 50 1020 := by
  intro G _ _ _ C Z data thick high quiet
  obtain ⟨ε,p|p⟩ := density_cases (r := 1.02) (y := 0.28) (e := 0.114) (f := 0.073)
    data thick high quiet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact limit1020_0 data p
  · exact limit1020_1 data p

#print axioms limit1020_0
#print axioms limit1020_1
#print axioms rate1020

end Arxiv.«2612.03591».Lift
