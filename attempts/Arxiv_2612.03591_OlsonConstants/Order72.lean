/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit2x2x2x3x3
public import Orbit2x2x2x9
public import Orbit2x3x3x4
public import Orbit2x4x9
public import Orbit3x3x8
public import Orbit8x9

/-!
# The exact target for all abelian groups of order 72
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth Bounds Batch

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target72 (order : Fintype.card G = 72) : TargetExcluded G := by
  refine identified (k := 12) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 72 = [[2,2,2,3,3],[2,2,2,9],[2,3,3,4],[2,4,9],[3,3,8],[8,9]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact transferred2x2x2x3x3
  · exact transferred2x2x2x9
  · exact transferred2x3x3x4
  · exact transferred2x4x9
  · exact transferred3x3x8
  · exact transferred8x9

#print axioms target72

end Arxiv.«2612.03591».Exhaust.Orbit
