/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import parallel_data
public import parallel_probes
public import contactrows

/-!
# Kourovka 20.12. Every clause in the two parallel instances is necessary
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w V : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i : ℕ}
variable {C T : List Alphabet} {A B : Finset Alphabet} {u v p q : Alphabet} {s : List ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem flatSub : parallelA*parallelB*flatColumns.toFinset ⊆ flatOutputs.toFinset := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 50000000 in
theorem flatCovered : ∀ i ∈ List.range 20,
    Probe termAt parallelTarget tagAt parallelA parallelB flatColumns flatOutputs
      (flatGoals i) (parallelSingle i) (flatCompare i) := by
  decide +kernel

theorem flatSize : #flatColumns.toFinset = 5 := by decide +kernel

theorem flatHits [DecidableEq G] {a : G} (h2 : HasUniqueNProd 2 G)
    (dir : Directions (f wx) (f wy)) (inj : Set.InjOn f flatColumns.toFinset)
    (bad : ¬ Triple (parallelA.image f) (parallelB.image f)
      (band (flatColumns.toFinset.image f) a)) (i : ℕ) :
    AnyOn (Contact f (fun j => f (parallelTarget j)) termAt tagAt) (flatGoals i) := by
  have h := flatCovered (i%20) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  have r := h.forces h2 dir inj flatSub bad
  rw [show flatGoals (i%20) = flatGoals i by unfold flatGoals; rw [Nat.mod_mod]] at r
  exact r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem fourSub : parallelA*parallelB*fourColumns.toFinset ⊆ fourOutputs.toFinset := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 50000000 in
theorem fourCovered : ∀ i ∈ List.range 14,
    Probe termAt parallelTarget tagAt parallelA parallelB fourColumns fourOutputs
      (fourGoals i) (parallelSingle i) (fourCompare i) := by
  decide +kernel

theorem fourSize : #fourColumns.toFinset = 4 := by decide +kernel

theorem fourHits [DecidableEq G] {a : G} (h2 : HasUniqueNProd 2 G)
    (dir : Directions (f wx) (f wy)) (inj : Set.InjOn f fourColumns.toFinset)
    (bad : ¬ Triple (parallelA.image f) (parallelB.image f)
      (band (fourColumns.toFinset.image f) a)) (i : ℕ) :
    AnyOn (Contact f (fun j => f (parallelTarget j)) termAt tagAt) (fourGoals i) := by
  have h := fourCovered (i%14) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  have r := h.forces h2 dir inj fourSub bad
  rw [show fourGoals (i%14) = fourGoals i by unfold fourGoals; rw [Nat.mod_mod]] at r
  exact r

#print axioms flatSub
#print axioms flatCovered
#print axioms flatSize
#print axioms flatHits
#print axioms fourSub
#print axioms fourCovered
#print axioms fourSize
#print axioms fourHits

end Kourovka.«20.12»
