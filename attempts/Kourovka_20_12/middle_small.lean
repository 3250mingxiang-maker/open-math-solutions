/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import middle_limit
public import ordered435

/-!
# Kourovka 20.12. Consequence for all middle factors of size at most three
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem narrow_obstruction_of_finish (finish : Finish72) (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (cb : #B ≤ 3) :
    13 ≤ #A+#B+#C ∧ 72 ≤ #A*#B*#C :=
  size_from_five h2 (fun a b c => triple_435_of_finish finish h2 a b c) bad ha hb hc cb

omit [DecidableEq G] in
theorem ordered_narrow_of_finish (finish : Finish72) (h2 : HasUniqueNProd 2 G) (V : Fin 3 → Finset G)
    (hne : ∀ i, (V i).Nonempty) (cb : #(V 1) ≤ 3)
    (small : #(V 0)+#(V 1)+#(V 2) ≤ 12 ∨ #(V 0)*#(V 1)*#(V 2) < 72) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g := by
  classical
  apply Triple.ordered
  by_contra bad
  have h := narrow_obstruction_of_finish finish h2 bad (hne 0) (hne 1) (hne 2) cb
  omega

#print axioms narrow_obstruction_of_finish
#print axioms ordered_narrow_of_finish

end Kourovka.«20.12»
