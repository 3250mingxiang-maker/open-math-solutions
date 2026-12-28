/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SharpProof
public import Through79

/-!
# The exact statements from the remaining two ranges of orders
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage Bounds Growth

theorem all_orders (direct : RangeExcluded 80 323) (middle : RangeExcluded 324 4557)
    (G : Type) [AddCommGroup G] [Fintype G] :
    TargetExcluded G :=
  all_targets (Exhaust.Orbit.prefix79 direct) middle above_4558 G

theorem conditional_erdos_olson_threshold (direct : RangeExcluded 80 323)
    (middle : RangeExcluded 324 4557) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A := by
  intro G _ _
  exact (target_conclusions (all_orders direct middle G)).1

theorem conditional_subocz_conjecture (direct : RangeExcluded 80 323)
    (middle : RangeExcluded 324 4557) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _
  exact (target_conclusions (all_orders direct middle G)).2.1

theorem conditional_exact (direct : RangeExcluded 80 323)
    (middle : RangeExcluded 324 4557) :
    (∀ n : ℕ, 0 < n → olsonConstant (ZMod n) = candidate n+1) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G],
      Special (Fintype.card G) → ¬IsAddCyclic G →
      olsonConstant G < olsonConstant (ZMod (Fintype.card G))) :=
  candidate_formula (Exhaust.Orbit.prefix79 direct) middle above_4558

#print axioms all_orders
#print axioms conditional_erdos_olson_threshold
#print axioms conditional_subocz_conjecture
#print axioms conditional_exact

end Arxiv.«2612.03591».Threshold
