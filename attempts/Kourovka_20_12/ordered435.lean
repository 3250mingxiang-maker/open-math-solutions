/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import case71
public import case72
public import case85

/-!
# Kourovka 20.12. Conditional reduction for sizes four, three and five
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- Conditional on the last four propagation modules for case 72. -/
theorem triple_435_of_finish (finish : Finish72) (h2 : HasUniqueNProd 2 G) (ca : #A = 4) (cb : #B = 3) (cc : #C = 5) :
    Triple A B C := by
  by_contra bad
  obtain ⟨x,y,u,v,w,h|h|h⟩ := normal_forms_435 h2 bad ca cb cc
  · exact no_71 h2 x y u v w h
  · exact no_72_of_finish finish h2 x y u v w h
  exact no_85 h2 x y u v w h

theorem triple_534_of_finish (finish : Finish72) (h2 : HasUniqueNProd 2 G) (ca : #A = 5) (cb : #B = 3) (cc : #C = 4) :
    Triple A B C :=
  reverse_triple (triple_435_of_finish finish h2 (by rw [card_inv,cc]) (by rw [card_inv,cb]) (by rw [card_inv,ca]))

/-- The original formulation with ordered tuples. -/
theorem ordered_435_of_finish (finish : Finish72) (h2 : HasUniqueNProd 2 G) {V : Fin 3 → Finset G} (cb : #(V 1) = 3)
    (ends : (#(V 0) = 4 ∧ #(V 2) = 5) ∨ (#(V 0) = 5 ∧ #(V 2) = 4)) :
    ∃ g : G, ∃! a : Fin 3 → G, (∀ i, a i ∈ V i) ∧ (List.ofFn a).prod = g :=
  reduce_435 h2 (no_71 h2) (no_72_of_finish finish h2) (no_85 h2) V cb ends

#print axioms triple_435_of_finish
#print axioms triple_534_of_finish
#print axioms ordered_435_of_finish

end Kourovka.«20.12»
