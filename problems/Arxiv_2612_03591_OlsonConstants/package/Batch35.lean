/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CheckAll

/-!
# Kernel verification of order 35
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

open Bounds

set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem computed35 : checkAll 35 10 (candidate 35+1) = true := by
  decide +kernel

theorem target35 {G : Type*} [AddCommGroup G] [Fintype G] (size : Fintype.card G = 35) :
    TargetExcluded G :=
  packed_target size (by decide) (by decide) computed35

#print axioms computed35
#print axioms target35

end Arxiv.«2612.03591».Exhaust.Packed
