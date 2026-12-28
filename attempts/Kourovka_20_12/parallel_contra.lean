/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import parallel_cover
public import parallel_probes

/-!
# Kourovka 20.12. Excluding a simultaneous cover of the singletons
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w V : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i : ℕ}
variable {C T : List Alphabet} {A B : Finset Alphabet} {u v p q : Alphabet} {s : List ℕ}

attribute [local irreducible] segment

theorem parallel_incompatible (checked : segment flatTerm 0 11483 = true)
    (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy)) :
    ForbidRange (Contact f (fun j => f (parallelTarget j)) termAt tagAt) flatDB 0 11483 :=
  termTest_segment (source := termLine) h2 dir checked

theorem parallel_contradiction (checked : segment flatTerm 0 11483 = true)
    (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy))
    (valid : ∀ i, AnyOn (Contact f (fun j => f (parallelTarget j)) termAt tagAt) (flatGoals i)) :
    False := by
  have run : coverRun flatDB flatGoals flatRef 11483 4281 = true := by
    rw [coverRun_segment];exact parallelSteps
  have all := coverRun_imp valid (parallel_incompatible checked h2 dir) run
  exact ForbidRange.done (n := 15763) all parallelEmpty

theorem four_contradiction (checked : segment flatTerm 0 11483 = true)
    (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy))
    (valid : ∀ i, AnyOn (Contact f (fun j => f (parallelTarget j)) termAt tagAt) (fourGoals i)) :
    False := by
  have run : coverRun fourDB fourGoals fourRef 11483 25 = true := by
    rw [coverRun_segment];exact fourSteps
  have base : ForbidRange (Contact f (fun j => f (parallelTarget j)) termAt tagAt)
      fourDB 0 11483 := by
    intro j lo hi
    rw [zero_add] at hi
    rw [fourDB,ite_eq_left hi]
    exact (parallel_incompatible checked h2 dir).start hi
  have all := coverRun_imp valid base run
  exact ForbidRange.done (n := 11507) all fourEmpty

#print axioms parallel_incompatible
#print axioms parallel_contradiction
#print axioms four_contradiction

end Kourovka.«20.12»
