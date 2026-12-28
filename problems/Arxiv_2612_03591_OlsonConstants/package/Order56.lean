/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit2x4x7
public import Orbit7x8

/-!
# The exact target for all abelian groups of order 56
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target56 (order : Fintype.card G = 56) : TargetExcluded G := by
  refine identified (k := 11) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 56 = [[2,2,2,7],[2,4,7],[7,8]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact binary_56
  · exact transferred2x4x7
  · exact transferred7x8

#print axioms target56

end Arxiv.«2612.03591».Exhaust.Orbit
