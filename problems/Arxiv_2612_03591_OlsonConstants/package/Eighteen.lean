/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Factors
public import Formula

/-!
# Exact finite tests from order 6 through 18

All reductions are checked by the kernel. The cut is the candidate
maximum plus one, using the convention of the specification.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Bounds

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem order6 : testOrder 6 (candidate 6+1) = true := by decide +kernel
theorem order7 : testOrder 7 (candidate 7+1) = true := by decide +kernel
theorem order8 : testOrder 8 (candidate 8+1) = true := by decide +kernel
theorem order9 : testOrder 9 (candidate 9+1) = true := by decide +kernel
theorem order10 : testOrder 10 (candidate 10+1) = true := by decide +kernel
theorem order11 : testOrder 11 (candidate 11+1) = true := by decide +kernel
theorem order12 : testOrder 12 (candidate 12+1) = true := by decide +kernel
theorem order13 : testOrder 13 (candidate 13+1) = true := by decide +kernel
theorem order14 : testOrder 14 (candidate 14+1) = true := by decide +kernel
theorem order15 : testOrder 15 (candidate 15+1) = true := by decide +kernel
theorem order16 : testOrder 16 (candidate 16+1) = true := by decide +kernel
theorem order17 : testOrder 17 (candidate 17+1) = true := by decide +kernel
theorem order18 : testOrder 18 (candidate 18+1) = true := by decide +kernel


#print axioms order6
#print axioms order7
#print axioms order8
#print axioms order9
#print axioms order10
#print axioms order11
#print axioms order12
#print axioms order13
#print axioms order14
#print axioms order15
#print axioms order16
#print axioms order17
#print axioms order18

end Arxiv.«2612.03591».Exhaust
