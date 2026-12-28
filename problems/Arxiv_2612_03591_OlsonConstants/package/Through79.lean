/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Through69
public import RegularOrders
public import Order70
public import Order72
public import Order75
public import Order77
public import Order78

/-!
# Both statements and the cyclic formula through order 79
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds Batch

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem through79 (G : Type) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 79) :
    TargetExcluded G := by
  by_cases early : Fintype.card G ≤ 69
  · exact through69 G early
  generalize hc : Fintype.card G = n at hn early
  have lo : 70 ≤ n := by omega
  interval_cases n
  · exact target70 hc
  · let : Fact (Nat.Prime 71) := ⟨by decide⟩
    exact target_prime 71 (by decide) hc
  · exact target72 hc
  · let : Fact (Nat.Prime 73) := ⟨by decide⟩
    exact target_prime 73 (by decide) hc
  · let : Fact (Nat.Prime 37) := ⟨by decide⟩
    exact target_double 37 (by decide) hc
  · exact target75 hc
  · let : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact target_even hc ⟨38,rfl⟩ (by decide +kernel)
      (Projection.both_four_prime (p := 19) (by decide) hc).1
  · exact target77 hc
  · exact target78 hc
  · let : Fact (Nat.Prime 79) := ⟨by decide⟩
    exact target_prime 79 (by decide) hc

theorem conclusions_through79 (G : Type) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 79) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) ∧
    (Special (Fintype.card G) → ¬IsAddCyclic G →
      olsonConstant G < olsonConstant (ZMod (Fintype.card G))) :=
  target_conclusions (through79 G hn)

theorem cyclic_through79 {n : ℕ} [NeZero n] (hn : n ≤ 79) :
    olsonConstant (ZMod n) = candidate n+1 :=
  target_cyclic (through79 (ZMod n) (by rwa [ZMod.card]))

theorem prefix79 (rest : RangeExcluded 80 323) : RangeExcluded 48 323 := by
  intro G _ _ _ hi
  by_cases le : Fintype.card G ≤ 79
  · exact through79 G le
  exact rest G (by omega) hi

#print axioms through79
#print axioms conclusions_through79
#print axioms cyclic_through79
#print axioms prefix79

end Arxiv.«2612.03591».Exhaust.Orbit
