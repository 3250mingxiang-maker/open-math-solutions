/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CheckAll

/-!
# Kernel verification of order 32
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

open Bounds

set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem computed32 : checkAll 32 13 (candidate 32+1) = true := by
  decide +kernel

theorem target32 {G : Type*} [AddCommGroup G] [Fintype G] (size : Fintype.card G = 32) :
    TargetExcluded G :=
  packed_target size (by decide) (by decide) computed32

#print axioms computed32
#print axioms target32

end Arxiv.«2612.03591».Exhaust.Packed
