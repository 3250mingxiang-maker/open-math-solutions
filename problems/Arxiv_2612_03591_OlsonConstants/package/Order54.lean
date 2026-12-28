/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit2x3x3x3
public import Orbit2x3x9
public import Orbit2x27

/-!
# The exact target for all abelian groups of order 54
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target54 (order : Fintype.card G = 54) : TargetExcluded G := by
  refine identified (k := 11) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 54 = [[2,3,3,3],[2,3,9],[2,27]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact by_run checked2x3x3x3 (by decide) (by decide)
  · exact by_run checked2x3x9 (by decide) (by decide)
  · exact by_run checked2x27 (by decide) (by decide)

#print axioms target54

end Arxiv.«2612.03591».Exhaust.Orbit
