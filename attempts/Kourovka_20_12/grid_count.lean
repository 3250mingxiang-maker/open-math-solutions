/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mixedexact

/-!
# Kourovka 20.12. Counting the prefixes once the only repeated ones are known
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem row_single (hit : t ∈ A*B) (un : ¬ Multiple A B t) : #(rowSet A B t) = 1 := by
  obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp hit
  apply le_antisymm
  · exact card_le_one.mpr fun i hi j hj => by
      by_contra ne
      exact un (multiple_of_rows hi hj (rowSet_subset hi) (rowSet_subset hj) ne)
  exact card_pos.mpr ⟨a,mem_rowSet.mpr ⟨ha,b,hb,e⟩⟩

theorem Marking.num_products (d : Marking A B C p q)
    (exactly : ∀ t, Multiple A B t → t = p ∨ t = q) : #A * #B = #(A*B)+2 := by
  let S : Finset G := {p,q}
  have sub : S ⊆ A*B := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨d.first.1,d.second.1⟩
  have row (v : G) (hv : v ∈ A*B) :
      #(rowSet A B v) = 1 + (if v ∈ S then 1 else 0) := by
    by_cases h : v ∈ S
    · rw [ite_eq_left h]
      rcases mem_insert.mp h with rfl|k
      · exact d.left
      rw [mem_singleton.mp k]
      exact d.right
    rw [ite_eq_right h,row_single hv]
    intro m
    exact h (by simpa only [S,mem_insert,mem_singleton] using exactly v m)
  have F : (A*B).filter (· ∈ S) = S := by
    ext v
    rw [mem_filter,and_iff_right_of_imp (fun h => sub h)]
  rw [Kourovka.«20.12».cell_count, sum_congr rfl row, sum_add_distrib, sum_const,smul_eq_mul,Nat.mul_one,
    ← sum_filter,F,sum_const,smul_eq_mul,Nat.mul_one]
  simp [S,d.ne]

theorem Marking.active_pair (d : Marking A B C p q) (bad : ¬ Triple A B C)
    (exactly : ∀ t, Multiple A B t → t = p ∨ t = q) :
    (∀ t, Active A B C t ↔ t = p ∨ t = q) ∧ ActiveIn (A*B) C {p,q} := by
  constructor
  · intro t
    refine ⟨fun u => exactly _ (u.multiple bad),?_⟩
    rintro (rfl|rfl)
    · exact d.first
    exact d.second
  intro v hv c hc u
  simpa only [mem_insert,mem_singleton] using exactly v (multiple_left bad hv hc u)

#print axioms row_single
#print axioms Marking.num_products
#print axioms Marking.active_pair

end Kourovka.«20.12»
