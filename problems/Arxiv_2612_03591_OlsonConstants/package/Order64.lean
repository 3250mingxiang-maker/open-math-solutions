/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import PowerLabels
public import Orbit2x2x16
public import Orbit2x32
public import Orbit4x16
public import Orbit8x8
public import Orbit64

/-!
# The exact target for all abelian groups of order 64
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target64 (order : Fintype.card G = 64) : TargetExcluded G := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine identified (k := 12) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 64 = [[2,2,2,2,2,2],[2,2,2,2,4],[2,2,2,8],[2,2,4,4],[2,2,16],[2,4,8],[2,32],[4,4,4],[4,16],[8,8],[64]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact power_exclusion 2 [1,1,1,1,1,1] (by decide)
  · exact power_exclusion 2 [1,1,1,1,2] (by decide)
  · exact power_exclusion 2 [1,1,1,3] (by decide)
  · exact power_exclusion 2 [1,1,2,2] (by decide)
  · exact checked2x2x16
  · exact power_exclusion 2 [1,2,3] (by decide)
  · exact checked2x32
  · exact power_exclusion 2 [2,2,2] (by decide)
  · exact checked4x16
  · exact checked8x8
  · exact checked64

#print axioms target64

end Arxiv.«2612.03591».Exhaust.Orbit
