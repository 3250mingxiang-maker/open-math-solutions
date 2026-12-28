/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit5x11

/-!
# The exact target for all abelian groups of order 55
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target55 (order : Fintype.card G = 55) : TargetExcluded G := by
  refine identified (k := 11) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 55 = [[5,11]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl
  · exact by_run checked5x11 (by decide) (by decide)

#print axioms target55

end Arxiv.«2612.03591».Exhaust.Orbit
