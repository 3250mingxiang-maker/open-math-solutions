/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Cutover

/-!
# Both questions, the cyclic formula and strict comparison above a concrete cutoff
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Bounds

theorem effective_target (G : Type) [AddCommGroup G] [Fintype G]
    (le : 30439502 ≤ Fintype.card G) : TargetExcluded G :=
  from_cut fifth_cut G (by decide) le

theorem effective_erdos_olson_threshold :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      30439502 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (effective_target G le)).1 A

theorem effective_subocz_conjecture :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 30439502 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (effective_target G le)).2.1

theorem effective_cyclic {n : ℕ} (h : 30439502 ≤ n) :
    olsonConstant (ZMod n) = candidate n+1 := by
  let : NeZero n := ⟨by omega⟩
  exact target_cyclic (effective_target (ZMod n) (by rwa [ZMod.card]))

theorem effective_strict (G : Type) [AddCommGroup G] [Fintype G]
    (le : 30439502 ≤ Fintype.card G) (odd : Special (Fintype.card G)) (nc : ¬IsAddCyclic G) :
    olsonConstant G < olsonConstant (ZMod (Fintype.card G)) :=
  (target_conclusions (effective_target G le)).2.2 odd nc

theorem remaining_orders (mid : RangeExcluded 48 30439501)
    (G : Type) [AddCommGroup G] [Fintype G] : TargetExcluded G := by
  by_cases small : Fintype.card G ≤ 47
  · exact Exhaust.through47 G small
  by_cases large : 30439502 ≤ Fintype.card G
  · exact effective_target G large
  exact mid G (by omega) (by omega)

#print axioms effective_target
#print axioms effective_erdos_olson_threshold
#print axioms effective_subocz_conjecture
#print axioms effective_cyclic
#print axioms effective_strict
#print axioms remaining_orders

end Arxiv.«2612.03591».Threshold
