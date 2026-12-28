/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import triangle_bins
public import triangle_check

/-!
# Kourovka 20.12. Checking the local capacities and the lists of contact pairs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i j : ℕ} {u v : G}

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

theorem first_limit : ValidBins triWord triTag 0 qqList firstBins firstPairs firstTriples := by
  decide +kernel

theorem second_limit : ValidBins triWord triTag 1 qsList secondBins secondPairs secondTriples := by
  decide +kernel

theorem third_limit : ValidBins triWord triTag 2 qsList thirdBins thirdPairs thirdTriples := by
  decide +kernel

theorem triChoices_sound [DecidableEq G] (h2 : HasUniqueNProd 2 G)
    (d : Directions (f wx) (f wy))
    (high : 6 ≤ hits f u qqList.val + hits f v qsList.val + hits f (v*u⁻¹) qsList.val)
    (i : ℕ) : AnyMask (Contact f (triTarget u v) triWord triTag) (triChoices i) := by
  have a := first_limit.bound h2 d u
  have b := second_limit.bound h2 d v
  have c := third_limit.bound h2 d (v*u⁻¹)
  unfold triChoices
  split
  · exact first_limit.hits h2 d (v := u) (by omega) (by simp [triTarget])
  split
  · exact second_limit.hits h2 d (v := v) (by omega) (by simp [triTarget])
  exact third_limit.hits h2 d (v := v*u⁻¹) (by omega) (by simp [triTarget])

#print axioms first_limit
#print axioms second_limit
#print axioms third_limit
#print axioms triChoices_sound

end Kourovka.«20.12»
