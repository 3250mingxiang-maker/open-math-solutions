/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RegularOrders
public import Orbit2x3x13

/-!
# The exact target for all abelian groups of order 78
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds Batch

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target78 (order : Fintype.card G = 78) : TargetExcluded G := by
  refine ordinary (k := 13) order (by decide) (by decide +kernel) ?_
  have all : types 78 = [[2,3,13]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl
  · exact transferred2x3x13

#print axioms target78

end Arxiv.«2612.03591».Exhaust.Orbit
