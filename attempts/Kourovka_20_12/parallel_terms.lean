/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import parallel_data

/-!
# Kourovka 20.12. Incompatible sets of contacts
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {P : ℕ → Prop} {m n i j k x y : ℕ} {s t : List ℕ}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_0 : segment flatTerm 0 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_1 : segment flatTerm 300 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_2 : segment flatTerm 600 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_3 : segment flatTerm 900 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_4 : segment flatTerm 1200 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_5 : segment flatTerm 1500 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_6 : segment flatTerm 1800 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_7 : segment flatTerm 2100 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_8 : segment flatTerm 2400 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_9 : segment flatTerm 2700 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_10 : segment flatTerm 3000 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_11 : segment flatTerm 3300 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_12 : segment flatTerm 3600 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_13 : segment flatTerm 3900 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_14 : segment flatTerm 4200 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_15 : segment flatTerm 4500 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_16 : segment flatTerm 4800 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_17 : segment flatTerm 5100 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_18 : segment flatTerm 5400 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_19 : segment flatTerm 5700 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_20 : segment flatTerm 6000 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_21 : segment flatTerm 6300 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_22 : segment flatTerm 6600 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_23 : segment flatTerm 6900 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_24 : segment flatTerm 7200 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_25 : segment flatTerm 7500 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_26 : segment flatTerm 7800 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_27 : segment flatTerm 8100 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_28 : segment flatTerm 8400 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_29 : segment flatTerm 8700 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_30 : segment flatTerm 9000 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_31 : segment flatTerm 9300 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_32 : segment flatTerm 9600 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_33 : segment flatTerm 9900 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_34 : segment flatTerm 10200 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_35 : segment flatTerm 10500 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_36 : segment flatTerm 10800 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_37 : segment flatTerm 11100 300 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem parallelTerms_38 : segment flatTerm 11400 83 = true := by
  decide +kernel

attribute [local irreducible] segment in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem parallelTerms : segment flatTerm 0 11483 = true :=
  (segment_add (segment_add (segment_add (segment_add (segment_add parallelTerms_0 parallelTerms_1) (segment_add parallelTerms_2 parallelTerms_3)) (segment_add (segment_add parallelTerms_4 parallelTerms_5) (segment_add parallelTerms_6 (segment_add parallelTerms_7 parallelTerms_8)))) (segment_add (segment_add (segment_add parallelTerms_9 parallelTerms_10) (segment_add parallelTerms_11 (segment_add parallelTerms_12 parallelTerms_13))) (segment_add (segment_add parallelTerms_14 parallelTerms_15) (segment_add parallelTerms_16 (segment_add parallelTerms_17 parallelTerms_18))))) (segment_add (segment_add (segment_add (segment_add parallelTerms_19 parallelTerms_20) (segment_add parallelTerms_21 (segment_add parallelTerms_22 parallelTerms_23))) (segment_add (segment_add parallelTerms_24 parallelTerms_25) (segment_add parallelTerms_26 (segment_add parallelTerms_27 parallelTerms_28)))) (segment_add (segment_add (segment_add parallelTerms_29 parallelTerms_30) (segment_add parallelTerms_31 (segment_add parallelTerms_32 parallelTerms_33))) (segment_add (segment_add parallelTerms_34 parallelTerms_35) (segment_add parallelTerms_36 (segment_add parallelTerms_37 parallelTerms_38))))))

#print axioms parallelTerms_0
#print axioms parallelTerms_1
#print axioms parallelTerms_2
#print axioms parallelTerms_3
#print axioms parallelTerms_4
#print axioms parallelTerms_5
#print axioms parallelTerms_6
#print axioms parallelTerms_7
#print axioms parallelTerms_8
#print axioms parallelTerms_9
#print axioms parallelTerms_10
#print axioms parallelTerms_11
#print axioms parallelTerms_12
#print axioms parallelTerms_13
#print axioms parallelTerms_14
#print axioms parallelTerms_15
#print axioms parallelTerms_16
#print axioms parallelTerms_17
#print axioms parallelTerms_18
#print axioms parallelTerms_19
#print axioms parallelTerms_20
#print axioms parallelTerms_21
#print axioms parallelTerms_22
#print axioms parallelTerms_23
#print axioms parallelTerms_24
#print axioms parallelTerms_25
#print axioms parallelTerms_26
#print axioms parallelTerms_27
#print axioms parallelTerms_28
#print axioms parallelTerms_29
#print axioms parallelTerms_30
#print axioms parallelTerms_31
#print axioms parallelTerms_32
#print axioms parallelTerms_33
#print axioms parallelTerms_34
#print axioms parallelTerms_35
#print axioms parallelTerms_36
#print axioms parallelTerms_37
#print axioms parallelTerms_38
#print axioms parallelTerms

end Kourovka.«20.12»
