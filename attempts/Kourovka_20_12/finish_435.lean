/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import middle_small
public import suffix72

/-!
# Kourovka 20.12. Instantiating the case 72 hypothesis of the earlier build
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C : Finset G}

theorem finish72_complete : Finish72 := horn72Finish

theorem no_72 (h2 : HasUniqueNProd 2 G) (x y u v w : G) :
    ¬ MarkedWords x y x 1 x u v w :=
  no_72_of_finish finish72_complete h2 x y u v w

theorem triple_435 (h2 : HasUniqueNProd 2 G) (ca : #A = 4) (cb : #B = 3) (cc : #C = 5) :
    Triple A B C := triple_435_of_finish finish72_complete h2 ca cb cc

theorem triple_534 (h2 : HasUniqueNProd 2 G) (ca : #A = 5) (cb : #B = 3) (cc : #C = 4) :
    Triple A B C := triple_534_of_finish finish72_complete h2 ca cb cc

theorem ordered_435 (h2 : HasUniqueNProd 2 G) {V : Fin 3 → Finset G} (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g :=
  ordered_435_of_finish finish72_complete h2 cb ends

theorem narrow_obstruction (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (cb : #B ≤ 3) :
    13 ≤ #A+#B+#C ∧ 72 ≤ #A*#B*#C :=
  narrow_obstruction_of_finish finish72_complete h2 bad ha hb hc cb

omit [DecidableEq G] in
theorem ordered_narrow (h2 : HasUniqueNProd 2 G) (V : Fin 3 → Finset G)
    (hne : ∀ i, (V i).Nonempty) (cb : #(V 1) ≤ 3)
    (small : #(V 0)+#(V 1)+#(V 2) ≤ 12 ∨ #(V 0)*#(V 1)*#(V 2) < 72) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g :=
  ordered_narrow_of_finish finish72_complete h2 V hne cb small

#print axioms finish72_complete
#print axioms no_72
#print axioms triple_435
#print axioms triple_534
#print axioms ordered_435
#print axioms narrow_obstruction
#print axioms ordered_narrow
end Kourovka.«20.12»
