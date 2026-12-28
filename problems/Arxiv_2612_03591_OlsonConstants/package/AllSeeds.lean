/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Shallow
public import Intermediate
public import Tall
public import Infinite

/-!
# Unconditional interval seeds from set size 720 and the remaining induction inputs
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

theorem all_seeds : IntervalSeeds := by
  intro G _ _ _ q _ p A f L large ha onto align levels short hi cap
  have box := make_rectangle (by omega) ha onto align levels short hi cap
  by_cases long : 11 ≤ L
  · exact ⟨_,tall_seed box (.inl long)⟩
  by_cases several : 3 ≤ L
  · exact ⟨_,intermediate_seed box several (by omega) large⟩
  exact shallow_seed box (by omega) large

theorem after_geometry (initial : InitialSizes)
    (progressions : ShortProgressions) : Bounds.Above 4558 :=
  above initial progressions all_seeds all_endpoints

#print axioms all_seeds
#print axioms after_geometry

end Arxiv.«2612.03591».Threshold
