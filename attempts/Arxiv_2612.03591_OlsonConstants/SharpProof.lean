/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ScheduleBook
public import ExtendCut

/-!
# The sharp estimates from size 96 and both conclusions from order 4,558
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

theorem from_96 : FromSize 96 := sharp_96 Exhaust.Orbit.through63

theorem above_4558 : Above 4558 := fun G _ _ _ => all_asymptotic from_96 G

theorem target_4558 (G : Type) [AddCommGroup G] [Fintype G] (le : 4558 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_4558 G (by decide) le

theorem erdos_olson_threshold_4558 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      4558 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_4558 G le)).1 A

theorem subocz_conjecture_4558 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 4558 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_4558 G le)).2.1

theorem exact_cyclic_4558 {n : ℕ} [NeZero n] (lo : 4558 ≤ n) :
    olsonConstant (ZMod n) = candidate n+1 :=
  target_cyclic (target_4558 (ZMod n) (by rwa [ZMod.card]))

theorem exceptional_4558 (G : Type) [AddCommGroup G] [Fintype G]
    (lo : 4558 ≤ Fintype.card G) (special : Special (Fintype.card G)) (nc : ¬IsAddCyclic G) :
    olsonConstant G < olsonConstant (ZMod (Fintype.card G)) :=
  (target_conclusions (target_4558 G lo)).2.2 special nc

#print axioms from_96
#print axioms above_4558
#print axioms target_4558
#print axioms erdos_olson_threshold_4558
#print axioms subocz_conjecture_4558
#print axioms exact_cyclic_4558
#print axioms exceptional_4558

end Arxiv.«2612.03591».Threshold
