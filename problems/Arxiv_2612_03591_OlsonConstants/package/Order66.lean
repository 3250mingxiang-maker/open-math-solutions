/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit2x3x11

/-!
# The exact target for all abelian groups of order 66
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target66 (order : Fintype.card G = 66) : TargetExcluded G := by
  refine identified (k := 12) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 66 = [[2,3,11]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl
  · exact transferred2x3x11

#print axioms target66

end Arxiv.«2612.03591».Exhaust.Orbit
