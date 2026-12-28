/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit2x5x5
public import Orbit2x25

/-!
# The exact target for all abelian groups of order 50
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target50 (order : Fintype.card G = 50) : TargetExcluded G := by
  refine identified (k := 10) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 50 = [[2,5,5],[2,25]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact by_run checked2x5x5 (by decide) (by decide)
  · exact by_run checked2x25 (by decide) (by decide)

#print axioms target50

end Arxiv.«2612.03591».Exhaust.Orbit
