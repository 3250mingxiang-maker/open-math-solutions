/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FullSeed
public import Further
public import Descent187

/-!
# The sharp estimates from size 187 and both conclusions from order 17,390
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A C : Finset G}

theorem finish_broad (hm : 187 ≤ A.card) (ht : A.card < 209)
    (way : Route C A) (hc : 80 ≤ C.card) (ha : IsZeroSumFree A)
    (crit : Critical A) (step : Lift.Broad C) : Estimate A := by
  obtain ⟨q,p,L,hq,onto,hl,short,box⟩ := step
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient A p
  obtain ⟨k,B,low,le,test,start⟩ := full_start way.1 hc ht ha onto align hl short
    (fun i hi => (hf i).trans_le (box i hi))
  exact finish_paid hm (by omega) way ha crit onto align (by omega) le test start

theorem from_187 : FromSize 187 := by
  refine from_generation (by decide) ?_
  intro E _ _ _ D hm ha gen
  by_cases top : 209 ≤ D.card
  · exact from_209 E D top ha
  by_cases crit : Critical D
  case neg => exact outside crit
  obtain ⟨C,big,way,found⟩ := Rates.reach_broad hm (by omega) ha crit gen
  exact finish_broad (by omega) (by omega) way big ha crit found

theorem above_17390 : Above 17390 := size_cut from_187 (by decide) (by decide)

theorem target_17390 (G : Type) [AddCommGroup G] [Fintype G] (le : 17390 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_17390 G (by decide) le

theorem erdos_olson_threshold_17390 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      17390 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_17390 G le)).1 A

theorem subocz_conjecture_17390 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 17390 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_17390 G le)).2.1

#print axioms finish_broad
#print axioms from_187
#print axioms above_17390
#print axioms target_17390
#print axioms erdos_olson_threshold_17390
#print axioms subocz_conjecture_17390

end Arxiv.«2612.03591».Threshold
