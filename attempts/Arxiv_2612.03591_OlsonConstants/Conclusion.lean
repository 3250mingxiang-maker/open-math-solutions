/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FiniteCut

/-!
# The full implication and the remaining inputs

The three hypotheses are the external steps in this attempt. The order cutoffs
match the tables. No external hypothesis is used through order 47.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Exhaust

def RangeExcluded (a b : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
    a ≤ Fintype.card G → Fintype.card G ≤ b → TargetExcluded G

def Above (a : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
    a ≤ Fintype.card G → StrongAsymptotic G

theorem all_targets (direct : RangeExcluded 48 323) (middle : RangeExcluded 324 4557)
    (analytic : Above 4558) (G : Type) [AddCommGroup G] [Fintype G] :
    TargetExcluded G := by
  refine join_targets ?_ middle analytic G
  intro H _ _ _ h
  by_cases first : Fintype.card H ≤ 47
  · exact through47 H first
  exact direct H (by omega) h

theorem candidate_formula (direct : RangeExcluded 48 323) (middle : RangeExcluded 324 4557)
    (analytic : Above 4558) :
    (∀ n : ℕ, 0 < n → olsonConstant (ZMod n) = candidate n+1) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G],
      Special (Fintype.card G) → ¬IsAddCyclic G →
      olsonConstant G < olsonConstant (ZMod (Fintype.card G))) := by
  constructor
  · intro n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact target_cyclic (all_targets direct middle analytic (ZMod n))
  · intro G _ _
    exact (target_conclusions (all_targets direct middle analytic G)).2.2

theorem erdos_of_inputs (direct : RangeExcluded 48 323) (middle : RangeExcluded 324 4557)
    (analytic : Above 4558) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A := by
  intro G _ _
  exact (target_conclusions (all_targets direct middle analytic G)).1

theorem subocz_of_inputs (direct : RangeExcluded 48 323) (middle : RangeExcluded 324 4557)
    (analytic : Above 4558) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _
  exact (target_conclusions (all_targets direct middle analytic G)).2.1

#print axioms all_targets
#print axioms candidate_formula
#print axioms erdos_of_inputs
#print axioms subocz_of_inputs

end Arxiv.«2612.03591».Bounds
