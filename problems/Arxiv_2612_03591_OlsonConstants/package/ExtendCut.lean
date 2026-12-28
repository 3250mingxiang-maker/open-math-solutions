/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Conclusion
public import Order48
public import Order49
public import Order50
public import Order51
public import Order54
public import Order55
public import Order56
public import Order60
public import Order63

/-!
# Both statements and the cyclic formula through order 63
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem through63 (G : Type) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 63) :
    TargetExcluded G := by
  by_cases early : Fintype.card G ≤ 47
  · exact through47 G early
  generalize hc : Fintype.card G = n at hn early
  have lo : 48 ≤ n := by omega
  interval_cases n
  · exact target48 hc
  · exact target49 hc
  · exact target50 hc
  · exact target51 hc
  · let : Fact (Nat.Prime 13) := ⟨by decide⟩
    exact target_square hc (by decide) (by decide) (by decide +kernel)
      (Projection.both_four_prime (p := 13) (by decide) hc).1
  · let : Fact (Nat.Prime 53) := ⟨by decide⟩
    exact target_prime 53 (by decide) hc
  · exact target54 hc
  · exact target55 hc
  · exact target56 hc
  · let : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact target_square hc (by decide) (by decide) (by decide +kernel)
      (Projection.both_triple_prime (p := 19) (by decide) hc).1
  · let : Fact (Nat.Prime 29) := ⟨by decide⟩
    exact target_twice 29 (by decide) hc (by decide) (by decide)
  · let : Fact (Nat.Prime 59) := ⟨by decide⟩
    exact target_prime 59 (by decide) hc
  · exact target60 hc
  · let : Fact (Nat.Prime 61) := ⟨by decide⟩
    exact target_prime 61 (by decide) hc
  · let : Fact (Nat.Prime 31) := ⟨by decide⟩
    exact target_twice 31 (by decide) hc (by decide) (by decide)
  · exact target63 hc

theorem conclusions_through63 (G : Type) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 63) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) ∧
    (Special (Fintype.card G) → ¬IsAddCyclic G →
      olsonConstant G < olsonConstant (ZMod (Fintype.card G))) :=
  target_conclusions (through63 G hn)

theorem cyclic_through63 {n : ℕ} [NeZero n] (hn : n ≤ 63) :
    olsonConstant (ZMod n) = candidate n+1 :=
  target_cyclic (through63 (ZMod n) (by rwa [ZMod.card]))

theorem prefix63 (rest : RangeExcluded 64 323) : RangeExcluded 48 323 := by
  intro G _ _ _ hi
  by_cases le : Fintype.card G ≤ 63
  · exact through63 G le
  exact rest G (by omega) hi

#print axioms through63
#print axioms conclusions_through63
#print axioms cyclic_through63
#print axioms prefix63

end Arxiv.«2612.03591».Exhaust.Orbit
