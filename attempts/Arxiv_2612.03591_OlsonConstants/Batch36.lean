/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CheckAll

/-!
# Kernel verification of order 36
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

open Bounds

set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem computed36 : checkAll 36 11 (candidate 36+1) = true := by
  decide +kernel

theorem target36 {G : Type*} [AddCommGroup G] [Fintype G] (size : Fintype.card G = 36) :
    TargetExcluded G :=
  packed_target size (by decide) (by decide) computed36

#print axioms computed36
#print axioms target36

end Arxiv.«2612.03591».Exhaust.Packed
