/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitRate

/-!
# A progression from loss at most 1.225 times the set size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε : ℝ}

set_option maxHeartbeats 4000000

theorem limit1225_0 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.031 0.4 1.225) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.7104 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.7104) (u := 0.724) (a := 0.4024)
    (v := 0.623) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.872) (u := 0.32) (a := 0.6122)
    (v := 0.948) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g3 := improve_expansion (z := 0.9928) (u := 0.018) (a := 0.6409)
    (v := 0.993) data bad p g2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem limit1225_1 (data : Shape C Z)
    (p : RateTest (directions C) Z C.card ε 0.022 0.5 1.225) : Progression C := by
  by_contra bad
  have g0 := initial_expansion data p (by norm_num) (show (0.599 : ℝ) ≤ 1 by norm_num)
  have g1 := improve_expansion (z := 0.599) (u := 0.802) (a := 0.3398)
    (v := 0.526) data bad p g0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g2 := improve_expansion (z := 0.756) (u := 0.488) (a := 0.5293)
    (v := 0.82) data bad p g1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g3 := improve_expansion (z := 0.937) (u := 0.126) (a := 0.5669)
    (v := 0.878) data bad p g2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have g4 := improve_expansion (z := 0.997) (u := 0.006) (a := 0.5703)
    (v := 0.883) data bad p g3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact sharpened_finish p g4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate1225 : Attainable 40 140 1225 := by
  intro G _ _ _ C Z data thick high quiet
  obtain ⟨ε,p|p⟩ := density_cases (r := 1.225) (y := 0.4) (e := 0.031) (f := 0.022)
    data thick high quiet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact limit1225_0 data p
  · exact limit1225_1 data p

#print axioms limit1225_0
#print axioms limit1225_1
#print axioms rate1225

end Arxiv.«2612.03591».Lift
