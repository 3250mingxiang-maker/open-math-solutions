/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Factors
public import Formula

/-!
# Exact finite tests from order 19 through 24

All reductions are checked by the kernel. The cut is the candidate
maximum plus one, using the convention of the specification.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Bounds

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem order19 : testOrder 19 (candidate 19+1) = true := by decide +kernel
theorem order20 : testOrder 20 (candidate 20+1) = true := by decide +kernel
theorem order21 : testOrder 21 (candidate 21+1) = true := by decide +kernel
theorem order22 : testOrder 22 (candidate 22+1) = true := by decide +kernel
theorem order23 : testOrder 23 (candidate 23+1) = true := by decide +kernel
theorem order24 : testOrder 24 (candidate 24+1) = true := by decide +kernel


#print axioms order19
#print axioms order20
#print axioms order21
#print axioms order22
#print axioms order23
#print axioms order24

end Arxiv.«2612.03591».Exhaust
