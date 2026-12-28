/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mixedpairs

/-!
# Kourovka 20.12. Exactly two multiple prefixes in every mixed grid with at most five columns
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem Directions.square_many (dir : Directions x y) (h2 : HasUniqueNProd 2 G)
    (sep : Disjoint (ratioPair x y a) (ratioPair x y b))
    (sub : ratioPair x y a ∪ ratioPair x y b ⊆ C) :
    8 ≤ #(singles (squareA x y) {1,x,y} C) + 6 * (#C - 4) := by
  let K := squareA x y
  let L : Finset G := {1,x,y}
  let R := ratioPair x y a ∪ ratioPair x y b
  have xy : x ≠ y := fun e => dir.one (by rw [← e];exact powerGroup_self _)
  have four : #R = 4 := by unfold R;rw [card_union_of_disjoint sep,ratio_card xy,ratio_card xy]
  have h := loss_union K L (ratioPair x y a) (ratioPair x y b)
  have bound : 8 ≤ #(singles K L R) := by
    have a' : #(K*L*ratioPair x y b ∩ singles K L (ratioPair x y a)) ≤ 4 :=
      dir.square_pair h2 sep
    have b' : #(K*L*ratioPair x y a ∩ singles K L (ratioPair x y b)) ≤ 4 :=
      dir.square_pair h2 sep.symm
    unfold penalty at h
    rw [inter_comm (singles _ _ _)] at h
    have i : #(singles K L (ratioPair x y a)) = 8 := dir.square_eight h2 _
    have j : #(singles K L (ratioPair x y b)) = 8 := dir.square_eight h2 _
    unfold R
    omega
  have cost : ∀ t ∈ C \ R, #(K*L*{t} ∩ singles K L R) ≤ 6 := by
    intro t ht
    have off := (mem_sdiff.mp ht).2
    rw [show R = ratioPair x y a ∪ ratioPair x y b from rfl,mem_union,not_or] at off
    have step := card_le_card (inter_subset_inter (Subset.refl (K*L*{t}))
      (singles_union K L (ratioPair x y a) (ratioPair x y b)))
    rw [inter_union_distrib_left] at step
    exact step.trans ((card_union_le _ _).trans
      (Nat.add_le_add (dir.square_point h2 off.1) (dir.square_point h2 off.2)))
  rw [← four]
  exact bound.trans (count_kept sub (fun _ ht => mem_singles.mp ht) cost)

theorem MixedRows.no_square (d : MixedRows x y u C) (size : #C ≤ 5) :
    u ≠ (x⁻¹*y)^2 := by
  intro e
  obtain ⟨a,b,sep,sub⟩ := d.square_apart e size
  have h := (d.square_directions e).square_many d.up sep sub
  have bad := d.bad
  rw [e] at bad
  rw [squareA,no_singles bad] at h
  omega

theorem MixedRows.exact_prefixes (d : MixedRows x y u C) (size : #C ≤ 5) :
    Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} t ↔ t = 1 ∨ t = u := by
  constructor
  · intro hit
    by_contra! miss
    exact d.no_square size (d.third d.marked size hit miss.1 miss.2).2.2
  rintro (rfl|rfl)
  · exact d.marked.first.multiple d.bad
  exact d.marked.second.multiple d.bad

#print axioms Directions.square_many
#print axioms MixedRows.no_square
#print axioms MixedRows.exact_prefixes

end Kourovka.«20.12»
