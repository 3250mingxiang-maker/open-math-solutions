/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Near
public import BySteps

/-!
# The sharp estimates from size 225 and both conclusions from order 25,199
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

theorem from_225 : FromSize 225 := by
  refine from_generation (by decide) ?_
  intro E _ _ _ D hm ha gen
  by_cases top : 250 ≤ D.card
  · exact from_250 E D top ha
  by_cases crit : Critical D
  case neg => exact outside crit
  obtain ⟨C,big,way,found⟩ := Tariffs.initial_trace hm (by omega) ha crit gen
  exact finish_pack (by omega) (by omega) way big ha crit found

theorem above_25199 : Above 25199 := size_cut from_225 (by decide) (by decide)

theorem target_25199 (G : Type) [AddCommGroup G] [Fintype G] (le : 25199 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_25199 G (by decide) le

theorem erdos_olson_threshold_25199 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      25199 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_25199 G le)).1 A

theorem subocz_conjecture_25199 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 25199 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_25199 G le)).2.1

#print axioms from_225
#print axioms above_25199
#print axioms target_25199
#print axioms erdos_olson_threshold_25199
#print axioms subocz_conjecture_25199

end Arxiv.«2612.03591».Threshold
