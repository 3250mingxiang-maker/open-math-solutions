/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Reduced
public import Descent209

/-!
# The sharp estimates from size 209 and both conclusions from order 21,735
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

theorem from_209 : FromSize 209 := by
  refine from_generation (by decide) ?_
  intro E _ _ _ D hm ha gen
  by_cases top : 225 ≤ D.card
  · exact from_225 E D top ha
  by_cases crit : Critical D
  case neg => exact outside crit
  obtain ⟨C,big,way,found⟩ := Rates.reach_eighty hm (by omega) ha crit gen
  exact finish_pack (by omega) (by omega) way big ha crit found

theorem above_21735 : Above 21735 := size_cut from_209 (by decide) (by decide)

theorem target_21735 (G : Type) [AddCommGroup G] [Fintype G] (le : 21735 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_21735 G (by decide) le

theorem erdos_olson_threshold_21735 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      21735 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_21735 G le)).1 A

theorem subocz_conjecture_21735 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 21735 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_21735 G le)).2.1

#print axioms from_209
#print axioms above_21735
#print axioms target_21735
#print axioms erdos_olson_threshold_21735
#print axioms subocz_conjecture_21735

end Arxiv.«2612.03591».Threshold
