/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CheckAll

/-!
# Kernel verification of order 40
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

open Bounds

set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem computed40 : checkAll 40 13 (candidate 40+1) = true := by
  decide +kernel

theorem target40 {G : Type*} [AddCommGroup G] [Fintype G] (size : Fintype.card G = 40) :
    TargetExcluded G :=
  packed_target size (by decide) (by decide) computed40

#print axioms computed40
#print axioms target40

end Arxiv.«2612.03591».Exhaust.Packed
