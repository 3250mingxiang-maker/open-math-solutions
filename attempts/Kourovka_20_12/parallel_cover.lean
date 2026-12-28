/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import parallel_data

/-!
# Kourovka 20.12. Certifying the two covering contradictions
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {P : ℕ → Prop} {m n i j k x y : ℕ} {s t : List ℕ}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_0 : segment flatCheck 11483 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_1 : segment flatCheck 11733 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_2 : segment flatCheck 11983 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_3 : segment flatCheck 12233 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_4 : segment flatCheck 12483 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_5 : segment flatCheck 12733 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_6 : segment flatCheck 12983 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_7 : segment flatCheck 13233 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_8 : segment flatCheck 13483 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_9 : segment flatCheck 13733 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_10 : segment flatCheck 13983 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_11 : segment flatCheck 14233 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_12 : segment flatCheck 14483 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_13 : segment flatCheck 14733 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_14 : segment flatCheck 14983 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_15 : segment flatCheck 15233 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_16 : segment flatCheck 15483 250 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelSteps_17 : segment flatCheck 15733 31 = true := by
  decide +kernel

attribute [local irreducible] segment in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem parallelSteps : segment flatCheck 11483 4281 = true :=
  (segment_add (segment_add (segment_add (segment_add parallelSteps_0 parallelSteps_1) (segment_add parallelSteps_2 parallelSteps_3)) (segment_add (segment_add parallelSteps_4 parallelSteps_5) (segment_add parallelSteps_6 (segment_add parallelSteps_7 parallelSteps_8)))) (segment_add (segment_add (segment_add parallelSteps_9 parallelSteps_10) (segment_add parallelSteps_11 parallelSteps_12)) (segment_add (segment_add parallelSteps_13 parallelSteps_14) (segment_add parallelSteps_15 (segment_add parallelSteps_16 parallelSteps_17)))))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem fourSteps_0 : segment fourCheck 11483 25 = true := by
  decide +kernel

attribute [local irreducible] segment in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fourSteps : segment fourCheck 11483 25 = true :=
  fourSteps_0

theorem parallelEmpty : flatDB 15763 = 0 := by decide +kernel

theorem fourEmpty : fourDB 11507 = 0 := by decide +kernel

#print axioms parallelSteps_0
#print axioms parallelSteps_1
#print axioms parallelSteps_2
#print axioms parallelSteps_3
#print axioms parallelSteps_4
#print axioms parallelSteps_5
#print axioms parallelSteps_6
#print axioms parallelSteps_7
#print axioms parallelSteps_8
#print axioms parallelSteps_9
#print axioms parallelSteps_10
#print axioms parallelSteps_11
#print axioms parallelSteps_12
#print axioms parallelSteps_13
#print axioms parallelSteps_14
#print axioms parallelSteps_15
#print axioms parallelSteps_16
#print axioms parallelSteps_17
#print axioms parallelSteps
#print axioms fourSteps_0
#print axioms fourSteps
#print axioms parallelEmpty
#print axioms fourEmpty

end Kourovka.«20.12»
