/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import tree_cases
public import grid_count

/-!
# Kourovka 20.12. Nine distinct products for three by four, for any third factor
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {D : Fin 3 → Fin 3 → G} {q s t : Fin 3}

theorem Triad.fiber (h : Triad A B C a p D) (ca : #A = 3) (bad : ¬ Triple A B C) (i : Fin 3) :
    rowSet A B (p i) = A.erase (a i) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨m,w,hw,e⟩ := mem_rowSet.mp hx
    exact mem_erase.mpr ⟨fun k => h.missing i _ hw (k ▸ e),m⟩
  rw [card_erase_of_mem (h.list.mem _),ca]
  exact ((h.active i).multiple bad).row_card

theorem Triad.count (h : Triad A B C a p D)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty) :
    #(A*B) = 9 := by
  let S := markSet p
  have sub : S ⊆ A*B := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (h.active i).1
  have row (v : G) (hv : v ∈ A*B) :
      #(rowSet A B v) = 1 + (if v ∈ S then 1 else 0) := by
    by_cases m : v ∈ S
    · rw [ite_eq_left m]
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      rw [h.fiber ca bad,card_erase_of_mem (h.list.mem _),ca]
    rw [ite_eq_right m,row_single hv]
    intro mul
    obtain ⟨q,rfl⟩ := h.lists h2 bad ca cb hc mul
    exact m (mem_image_of_mem p (mem_univ q))
  have F : (A*B).filter (· ∈ S) = S := by
    ext v
    rw [mem_filter,and_iff_right_of_imp (fun e => sub e)]
  have count := Kourovka.«20.12».cell_count A B
  have size : #S = 3 := by
    rw [show S = univ.image p by rfl,card_image_of_injective _ h.injective]
    simp
  rw [ca,cb,sum_congr rfl row,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one,
    ← sum_filter,F,sum_const,smul_eq_mul,Nat.mul_one,size] at count
  omega

theorem nine_prefixes (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty) : #(A*B) = 9 := by
  obtain ⟨_,_,_,h⟩ := make_triad h2 bad ca (card_pos.mp (by omega)) hc
  exact h.count h2 bad ca cb hc

#print axioms Triad.fiber
#print axioms Triad.count
#print axioms nine_prefixes

end Kourovka.«20.12»
