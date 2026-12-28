/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CheckAll

/-!
# Kernel verification of order 33
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

open Bounds

set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem computed33 : checkAll 33 10 (candidate 33+1) = true := by
  decide +kernel

theorem target33 {G : Type*} [AddCommGroup G] [Fintype G] (size : Fintype.card G = 33) :
    TargetExcluded G :=
  packed_target size (by decide) (by decide) computed33

#print axioms computed33
#print axioms target33

end Arxiv.«2612.03591».Exhaust.Packed
