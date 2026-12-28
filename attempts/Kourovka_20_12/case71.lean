/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_lift
public import horn71_seeds
public import horn71_stops
public import horn71_algebra
public import horn71_unsat

/-!
# Kourovka 20.12. Exclusion of the parallel case 71
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem no_71 (h2 : HasUniqueNProd 2 G) (x y u v w : G) :
    ¬ MarkedWords x y x 1 1 u v w := by
  intro g
  obtain ⟨_,d⟩ := encode71 h2 g
  have initial := horn71Seeds d
  have excluded := horn71Valid d.data
  have input := horn71Algebra h2 excluded initial
  exact horn71Unsat input

#print axioms no_71

end Kourovka.«20.12»
