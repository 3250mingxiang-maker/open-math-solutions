/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SharpRange
public import Schedule0
public import Schedule1
public import Schedule2
public import Schedule3
public import Schedule4
public import Schedule5
public import Schedule6

/-!
# All seven schedules give the estimates from size ninety-six
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Schedules Rates

theorem enough_rates : Enough rateBook := by
  intro i hi
  interval_cases i
  · exact ⟨lower0,Schedules.plan0,schedule0⟩
  · exact ⟨lower1,Schedules.plan1,schedule1⟩
  · exact ⟨lower2,Schedules.plan2,schedule2⟩
  · exact ⟨lower3,Schedules.plan3,schedule3⟩
  · exact ⟨lower4,Schedules.plan4,schedule4⟩
  · exact ⟨lower5,Schedules.plan5,schedule5⟩
  · exact ⟨lower6,Schedules.plan6,schedule6⟩

theorem sharp_96 (prefixProof : Prefix 63) : FromSize 96 :=
  sharp_from_schedules prefixProof valid_book enough_rates

#print axioms enough_rates
#print axioms sharp_96

end Arxiv.«2612.03591».Threshold
