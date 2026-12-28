/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import triangle_data

/-!
# Kourovka 20.12. Checking the pair and triangle obstructions
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i j : ℕ} {u v : G}
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem differenceProofs_0 : segment triDiffOk 0 220 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem differenceProofs_1 : segment triDiffOk 220 220 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem differenceProofs_2 : segment triDiffOk 440 220 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem differenceProofs_3 : segment triDiffOk 660 220 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem differenceProofs_4 : segment triDiffOk 880 187 = true := by
  decide +kernel

attribute [local irreducible] segment in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem differenceProofs : segment triDiffOk 0 1067 = true :=
  (segment_add (segment_add differenceProofs_0 differenceProofs_1) (segment_add differenceProofs_2 (segment_add differenceProofs_3 differenceProofs_4)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_0 : segment triTestOk 1067 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_1 : segment triTestOk 1267 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_2 : segment triTestOk 1467 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_3 : segment triTestOk 1667 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_4 : segment triTestOk 1867 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_5 : segment triTestOk 2067 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_6 : segment triTestOk 2267 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_7 : segment triTestOk 2467 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_8 : segment triTestOk 2667 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_9 : segment triTestOk 2867 200 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleProofs_10 : segment triTestOk 3067 198 = true := by
  decide +kernel

attribute [local irreducible] segment in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem triangleProofs : segment triTestOk 1067 2198 = true :=
  (segment_add (segment_add (segment_add triangleProofs_0 triangleProofs_1) (segment_add triangleProofs_2 (segment_add triangleProofs_3 triangleProofs_4))) (segment_add (segment_add triangleProofs_5 (segment_add triangleProofs_6 triangleProofs_7)) (segment_add triangleProofs_8 (segment_add triangleProofs_9 triangleProofs_10))))

#print axioms differenceProofs_0
#print axioms differenceProofs_1
#print axioms differenceProofs_2
#print axioms differenceProofs_3
#print axioms differenceProofs_4
#print axioms differenceProofs
#print axioms triangleProofs_0
#print axioms triangleProofs_1
#print axioms triangleProofs_2
#print axioms triangleProofs_3
#print axioms triangleProofs_4
#print axioms triangleProofs_5
#print axioms triangleProofs_6
#print axioms triangleProofs_7
#print axioms triangleProofs_8
#print axioms triangleProofs_9
#print axioms triangleProofs_10
#print axioms triangleProofs

end Kourovka.«20.12»
