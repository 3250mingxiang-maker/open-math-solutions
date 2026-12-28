/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TwoRanges

/-!
# At most three applications of the moment estimate force a short progression
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε : ℝ}

theorem low_density (data : Shape C Z)
    (p : Parameters (directions C) Z C.card ε 0.049 0.29) : Progression C := by
  by_contra bad
  have grow := first_expansion data p (show (0.80976 : ℝ) ≤ 1 by norm_num)
  have a := force_peak (z := 0.80976) (u := 0.656) (a := 0.4413) p grow
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have grow' := expansion_from_peak (t := 0.684) data bad p.positive (by norm_num)
    (p.limit.trans (by norm_num)) p.moves a (p.limit.trans (by norm_num)) (by norm_num)
  have b := force_peak (z := 0.92286) (u := 0.266) (a := 0.6274) p grow'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have last := expansion_from_peak (t := 0.972) data bad p.positive (by norm_num)
    (p.limit.trans (by norm_num)) p.moves b (p.limit.trans (by norm_num)) (by norm_num)
  exact final_test p last (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem high_density (data : Shape C Z)
    (p : Parameters (directions C) Z C.card ε 0.028 0.5) : Progression C := by
  by_contra bad
  have grow := first_expansion data p (show (0.595 : ℝ) ≤ 1 by norm_num)
  have a := force_peak (z := 0.595) (u := 0.81) (a := 0.328) p grow
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have grow' := expansion_from_peak (t := 0.508) data bad p.positive (by norm_num)
    (p.limit.trans (by norm_num)) p.moves a (p.limit.trans (by norm_num)) (by norm_num)
  have b := force_peak (z := 0.725) (u := 0.55) (a := 0.5) p grow'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have grow'' := expansion_from_peak (t := 0.775) data bad p.positive (by norm_num)
    (p.limit.trans (by norm_num)) p.moves b (p.limit.trans (by norm_num)) (by norm_num)
  have f := force_peak (z := 0.865) (u := 0.27) (a := 0.535) p grow''
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have last := expansion_from_peak (t := 0.829) data bad p.positive (by norm_num)
    (p.limit.trans (by norm_num)) p.moves f (p.limit.trans (by norm_num)) (by norm_num)
  exact final_test p last (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem all_progressions : ShortProgressions := by
  intro H _ _ _ n A B data
  obtain ⟨e,p|p⟩ := choose_parameters data
  · exact low_density (window_shape data) p
  · exact high_density (window_shape data) p

#print axioms low_density
#print axioms high_density
#print axioms all_progressions

end Arxiv.«2612.03591».Lift
