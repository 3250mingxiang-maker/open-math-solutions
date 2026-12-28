/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ExtendCut
public import Order64
public import Order65
public import Order66

/-!
# Both statements and the cyclic formula through order 69
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem through69 (G : Type) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 69) :
    TargetExcluded G := by
  by_cases early : Fintype.card G ≤ 63
  · exact through63 G early
  generalize hc : Fintype.card G = n at hn early
  have lo : 64 ≤ n := by omega
  interval_cases n
  · exact target64 hc
  · exact target65 hc
  · exact target66 hc
  · let : Fact (Nat.Prime 67) := ⟨by decide⟩
    exact target_prime 67 (by decide) hc
  · let : Fact (Nat.Prime 17) := ⟨by decide⟩
    exact target_square hc (by decide) (by decide) (by decide +kernel)
      (Projection.both_four_prime (p := 17) (by decide) hc).1
  · let : Fact (Nat.Prime 23) := ⟨by decide⟩
    exact target_square hc (by decide) (by decide) (by decide +kernel)
      (Projection.both_triple_prime (p := 23) (by decide) hc).1

theorem conclusions_through69 (G : Type) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 69) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) ∧
    (Special (Fintype.card G) → ¬IsAddCyclic G →
      olsonConstant G < olsonConstant (ZMod (Fintype.card G))) :=
  target_conclusions (through69 G hn)

theorem cyclic_through69 {n : ℕ} [NeZero n] (hn : n ≤ 69) :
    olsonConstant (ZMod n) = candidate n+1 :=
  target_cyclic (through69 (ZMod n) (by rwa [ZMod.card]))

theorem prefix69 (rest : RangeExcluded 70 323) : RangeExcluded 48 323 := by
  intro G _ _ _ hi
  by_cases le : Fintype.card G ≤ 69
  · exact through69 G le
  exact rest G (by omega) hi

#print axioms through69
#print axioms conclusions_through69
#print axioms cyclic_through69
#print axioms prefix69

end Arxiv.«2612.03591».Exhaust.Orbit
