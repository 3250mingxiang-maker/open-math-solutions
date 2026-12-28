/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import squarelabels
public import heavypair

/-!
# Kourovka 20.12. Two universal bounds for one paired block of the square grid
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

set_option maxHeartbeats 15000000 in
theorem square_pair_multiset :
    crossWords squareGrid squareOnes =
      capWords squareKey squareBins true + Multiset.replicate 8 1 +
        Multiset.replicate 4 wd + Multiset.replicate 4 wd⁻¹ := by
  decide +kernel

set_option maxHeartbeats 15000000 in
theorem square_point_multiset :
    crossWords squarePrefix squareOnes =
      capWords squareKey squareBins false + Multiset.replicate 4 1 + Multiset.replicate 4 wd := by
  decide +kernel

theorem square_pair_hits (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (one : g ≠ 1) (next : g ≠ f wd) (prev : g ≠ f (wd⁻¹)) :
    hits f g (crossWords squareGrid squareOnes) ≤ 4 := by
  rw [square_pair_multiset,hits_add,hits_add,hits_add,hits_replicate,hits_replicate,
    hits_replicate,map_one,ite_eq_right one.symm,ite_eq_right next.symm,ite_eq_right prev.symm,
    add_zero,add_zero,add_zero]
  exact four_groups_limit ((verifyCaps_sound h2 d all_square_conflicts).view true)
    square_high_test square_low_test (verifyCaps_sound h2 d square_pair_checked)

theorem square_point_hits (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (one : g ≠ 1) (next : g ≠ f wd) :
    hits f g (crossWords squarePrefix squareOnes) ≤ 3 := by
  rw [square_point_multiset,hits_add,hits_add,hits_replicate,hits_replicate,
    map_one,ite_eq_right one.symm,ite_eq_right next.symm,add_zero,add_zero]
  exact dual_limit h2 d g all_square_conflicts square_point_checked

#print axioms square_pair_multiset
#print axioms square_point_multiset
#print axioms square_pair_hits
#print axioms square_point_hits

end Kourovka.«20.12»
