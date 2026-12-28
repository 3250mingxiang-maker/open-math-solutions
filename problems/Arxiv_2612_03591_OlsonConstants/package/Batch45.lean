/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CheckAll

/-!
# Kernel verification of order 45
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

open Bounds

set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem computed45 : checkAll 45 12 (candidate 45+1) = true := by
  decide +kernel

theorem target45 {G : Type*} [AddCommGroup G] [Fintype G] (size : Fintype.card G = 45) :
    TargetExcluded G :=
  packed_target size (by decide) (by decide) computed45

#print axioms computed45
#print axioms target45

end Arxiv.«2612.03591».Exhaust.Packed
