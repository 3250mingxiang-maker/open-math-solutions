/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit2x2x3x5
public import Orbit3x4x5

/-!
# The exact target for all abelian groups of order 60
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target60 (order : Fintype.card G = 60) : TargetExcluded G := by
  refine identified (k := 11) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 60 = [[2,2,3,5],[3,4,5]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact transferred2x2x3x5
  · exact transferred3x4x5

#print axioms target60

end Arxiv.«2612.03591».Exhaust.Orbit
