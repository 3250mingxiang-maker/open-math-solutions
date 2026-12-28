/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Factors
public import Formula

/-!
# Exact finite tests from order 28 through 31

All reductions are checked by the kernel. The cut is the candidate
maximum plus one, using the convention of the specification.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Bounds

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem order28 : testOrder 28 (candidate 28+1) = true := by decide +kernel
theorem order29 : testOrder 29 (candidate 29+1) = true := by decide +kernel
theorem order30 : testOrder 30 (candidate 30+1) = true := by decide +kernel
theorem order31 : testOrder 31 (candidate 31+1) = true := by decide +kernel


#print axioms order28
#print axioms order29
#print axioms order30
#print axioms order31

end Arxiv.«2612.03591».Exhaust
