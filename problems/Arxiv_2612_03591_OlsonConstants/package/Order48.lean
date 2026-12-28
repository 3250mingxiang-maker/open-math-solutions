/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit2x2x3x4
public import Orbit2x3x8
public import Orbit3x4x4
public import Orbit3x16

/-!
# The exact target for all abelian groups of order 48
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target48 (order : Fintype.card G = 48) : TargetExcluded G := by
  refine identified (k := 10) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 48 = [[2,2,2,2,3],[2,2,3,4],[2,3,8],[3,4,4],[3,16]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact binary_48
  · exact checked2x2x3x4
  · exact by_run checked2x3x8 (by decide) (by decide)
  · exact by_run checked3x4x4 (by decide) (by decide)
  · exact by_run checked3x16 (by decide) (by decide)

#print axioms target48

end Arxiv.«2612.03591».Exhaust.Orbit
