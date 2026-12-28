/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import captest
public import capgroups

/-!
# Kourovka 20.12. Checking the paired-block bound by four groups
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

def pairBins := binView squareBins true

set_option maxHeartbeats 2000000 in
theorem square_high_test : excesses [] 2 (pairBins.take 12) = [] := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem square_low_test :
    ∀ t ∈ fourGroups (pairBins.drop 12), excesses [] 1 t = [] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem square_pair_checked :
    verifyCaps squareKey (withHeavy (pairBins.take 12) (pairBins.drop 12))
      squarePairChecks = true := by
  decide +kernel

#print axioms square_high_test
#print axioms square_low_test
#print axioms square_pair_checked

end Kourovka.«20.12»
