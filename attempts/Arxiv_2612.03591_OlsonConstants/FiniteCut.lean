/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Shortcuts
public import Batch32
public import Batch33
public import Batch35
public import Batch36
public import Batch40
public import Batch42
public import Batch45

/-!
# The two exact statements in the initial range
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Bounds Packed

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem further {n : ℕ} (lo : 32 ≤ n) (hi : n ≤ 47) (hc : Fintype.card G = n) :
    TargetExcluded G := by
  interval_cases n
  · exact target32 hc
  · exact target33 hc
  · let : Fact (Nat.Prime 17) := ⟨by decide⟩
    exact target_twice 17 (by decide) hc (by decide) (by decide)
  · exact target35 hc
  · exact target36 hc
  · let : Fact (Nat.Prime 37) := ⟨by decide⟩
    exact target_prime 37 (by decide) hc
  · let : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact target_twice 19 (by decide) hc (by decide) (by decide)
  · let : Fact (Nat.Prime 13) := ⟨by decide⟩
    exact target_square hc (by decide) (by decide) (by decide +kernel)
      (Projection.both_triple_prime (p := 13) (by decide) hc).1
  · exact target40 hc
  · let : Fact (Nat.Prime 41) := ⟨by decide⟩
    exact target_prime 41 (by decide) hc
  · exact target42 hc
  · let : Fact (Nat.Prime 43) := ⟨by decide⟩
    exact target_prime 43 (by decide) hc
  · let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact target_square hc (by decide) (by decide) (by decide +kernel)
      (Projection.both_four_prime (p := 11) (by decide) hc).1
  · exact target45 hc
  · let : Fact (Nat.Prime 23) := ⟨by decide⟩
    exact target_twice 23 (by decide) hc (by decide) (by decide)
  · let : Fact (Nat.Prime 47) := ⟨by decide⟩
    exact target_prime 47 (by decide) hc

theorem through47 (G : Type*) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 47) :
    TargetExcluded G := by
  by_cases lo : Fintype.card G ≤ 31
  · exact initial_target G lo
  exact further (by omega) hn rfl

theorem finite_conclusions (G : Type*) [AddCommGroup G] [Fintype G] (hn : Fintype.card G ≤ 47) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) ∧
    (Special (Fintype.card G) → ¬IsAddCyclic G →
      olsonConstant G < olsonConstant (ZMod (Fintype.card G))) :=
  target_conclusions (through47 G hn)

theorem finite_cyclic {n : ℕ} [NeZero n] (hn : n ≤ 47) :
    olsonConstant (ZMod n) = candidate n+1 :=
  target_cyclic (through47 (ZMod n) (by rwa [ZMod.card]))

#print axioms further
#print axioms through47
#print axioms finite_conclusions
#print axioms finite_cyclic

end Arxiv.«2612.03591».Exhaust
