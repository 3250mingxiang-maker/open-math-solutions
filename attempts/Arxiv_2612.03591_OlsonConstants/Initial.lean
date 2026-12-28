/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Eighteen
public import TwentyFour
public import TwentySeven
public import ThirtyOne
public import SmallOrder

/-!
# A complete initial interval for both exact questions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Bounds

theorem initial_checks (n : ℕ) (lo : 6 ≤ n) (hi : n ≤ 31) :
    testOrder n (candidate n+1) = true := by
  interval_cases n
  · exact order6
  · exact order7
  · exact order8
  · exact order9
  · exact order10
  · exact order11
  · exact order12
  · exact order13
  · exact order14
  · exact order15
  · exact order16
  · exact order17
  · exact order18
  · exact order19
  · exact order20
  · exact order21
  · exact order22
  · exact order23
  · exact order24
  · exact order25
  · exact order26
  · exact order27
  · exact order28
  · exact order29
  · exact order30
  · exact order31

theorem initial_target (G : Type*) [AddCommGroup G] [Fintype G]
    (hn : Fintype.card G ≤ 31) : TargetExcluded G := by
  by_cases ht : Fintype.card G ≤ 5
  · exact small_target ht
  exact test_target (by omega) (initial_checks _ (by omega) hn)

theorem both_initial (G : Type*) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 31) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) ∧
    (Special (Fintype.card G) → ¬IsAddCyclic G →
      olsonConstant G < olsonConstant (ZMod (Fintype.card G))) :=
  target_conclusions (initial_target G hn)

theorem cyclic_initial {n : ℕ} [NeZero n] (hn : n ≤ 31) :
    olsonConstant (ZMod n) = candidate n+1 :=
  target_cyclic (initial_target (ZMod n) (by rwa [ZMod.card]))

#print axioms initial_checks
#print axioms initial_target
#print axioms both_initial
#print axioms cyclic_initial

end Arxiv.«2612.03591».Exhaust
