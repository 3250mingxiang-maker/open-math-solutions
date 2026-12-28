/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import squaredata

/-!
# Kourovka 20.12. Verifying all square-case comparison certificates
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem all_square_conflicts :
    verifyCaps squareKey (conflicts squareBins) squareConflicts = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem square_point_checked :
    verifyCaps squareKey (excesses [] 3 (binView squareBins false)) squarePointChecks = true := by
  decide +kernel


#print axioms all_square_conflicts
#print axioms square_point_checked

end Kourovka.«20.12»
