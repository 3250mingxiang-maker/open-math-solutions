/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RegularOrders
public import Orbit7x11

/-!
# The exact target for all abelian groups of order 77
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds Batch

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target77 (order : Fintype.card G = 77) : TargetExcluded G := by
  refine ordinary (k := 13) order (by decide) (by decide +kernel) ?_
  have all : types 77 = [[7,11]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl
  · exact transferred7x11

#print axioms target77

end Arxiv.«2612.03591».Exhaust.Orbit
