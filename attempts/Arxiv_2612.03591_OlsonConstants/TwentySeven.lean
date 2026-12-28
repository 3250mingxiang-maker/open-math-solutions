/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Factors
public import Formula

/-!
# Exact finite tests from order 25 through 27

All reductions are checked by the kernel. The cut is the candidate
maximum plus one, using the convention of the specification.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Bounds

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem order25 : testOrder 25 (candidate 25+1) = true := by decide +kernel
theorem order26 : testOrder 26 (candidate 26+1) = true := by decide +kernel
theorem order27 : testOrder 27 (candidate 27+1) = true := by decide +kernel


#print axioms order25
#print axioms order26
#print axioms order27

end Arxiv.«2612.03591».Exhaust
