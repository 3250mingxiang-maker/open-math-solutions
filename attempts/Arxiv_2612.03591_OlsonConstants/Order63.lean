/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LabelBounds
public import Orbit3x3x7
public import Orbit7x9

/-!
# The exact target for all abelian groups of order 63
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem target63 (order : Fintype.card G = 63) : TargetExcluded G := by
  refine identified (k := 11) order (by decide) (by decide) (by decide +kernel) ?_
  have all : types 63 = [[3,3,7],[7,9]] := by decide +kernel
  intro f hf
  rw [all] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact transferred3x3x7
  · exact transferred7x9

#print axioms target63

end Arxiv.«2612.03591».Exhaust.Orbit
