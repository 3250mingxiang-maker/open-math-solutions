/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import triangle_data

/-!
# Kourovka 20.12. Checking disjunctive coverage for all three horizontal families
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i j : ℕ} {u v : G}
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_0 : segment triStepOk 3265 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_1 : segment triStepOk 3297 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_2 : segment triStepOk 3329 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_3 : segment triStepOk 3361 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_4 : segment triStepOk 3393 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_5 : segment triStepOk 3425 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_6 : segment triStepOk 3457 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_7 : segment triStepOk 3489 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_8 : segment triStepOk 3521 32 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem triangleResolve_9 : segment triStepOk 3553 16 = true := by
  decide +kernel

attribute [local irreducible] segment in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem triangleResolve : segment triStepOk 3265 304 = true :=
  (segment_add (segment_add (segment_add triangleResolve_0 triangleResolve_1) (segment_add triangleResolve_2 (segment_add triangleResolve_3 triangleResolve_4))) (segment_add (segment_add triangleResolve_5 triangleResolve_6) (segment_add triangleResolve_7 (segment_add triangleResolve_8 triangleResolve_9))))

theorem triangleEmpty : triDB 3568 = 0 := by
  decide +kernel

#print axioms triangleResolve_0
#print axioms triangleResolve_1
#print axioms triangleResolve_2
#print axioms triangleResolve_3
#print axioms triangleResolve_4
#print axioms triangleResolve_5
#print axioms triangleResolve_6
#print axioms triangleResolve_7
#print axioms triangleResolve_8
#print axioms triangleResolve_9
#print axioms triangleResolve
#print axioms triangleEmpty

end Kourovka.«20.12»
