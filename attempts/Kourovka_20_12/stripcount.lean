/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import stripends

/-!
# Kourovka 20.12. A density inequality in every cyclic column of the square grid
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem count_kept (sub : D ⊆ C) (one : ∀ t ∈ S, SingleAt A B D t)
    (cost : ∀ t ∈ C \ D, #(A*B*{t} ∩ S) ≤ n) :
    #S ≤ #(singles A B C) + n * (#C - #D) := by
  let F (z : G) := A*B*{z} ∩ S
  have cover : S ⊆ singles A B C ∪ (C \ D).biUnion F := by
    intro t ht
    by_cases k : t ∈ A*B*(C \ D)
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp k
      exact mem_union_right _ (mem_biUnion.mpr ⟨b,hb,mem_inter.mpr
        ⟨mul_mem_mul ha (mem_singleton_self b),ht⟩⟩)
    have kept := keep_singles A B D (C \ D) (mem_sdiff.mpr ⟨mem_singles.mpr (one t ht),k⟩)
    rw [union_sdiff_of_subset sub] at kept
    exact mem_union_left _ kept
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((Finset.sum_le_sum (s := C \ D)
    (f := fun t => #(F t)) (g := fun _ => n) cost).trans ?_)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,mul_comm]

theorem Beyond.strip_count (h : Beyond g x) (h2 : HasUniqueNProd 2 G)
    (d : InAxis g D) (sub : D ⊆ C) (all : ∀ t ∈ C, t ∈ Subgroup.zpowers g → t ∈ D) :
    2 * #D + 2 * #(rim g D) ≤ #(singles (stripA g x) (stripB g x) C) + 4 * (#C - #D) := by
  rw [← h.strip_size h2 d]
  apply count_kept sub (fun _ ht => h.strip_single h2 d ht)
  intro t ht
  obtain ⟨hc,hd⟩ := mem_sdiff.mp ht
  exact h.strip_cost h2 (fun _ => d.located) (fun e => hd (all _ hc e))

theorem Beyond.strip_column (h : Beyond g x) (h2 : HasUniqueNProd 2 G) (hc : c ∈ C) :
    6 * #(column (Subgroup.zpowers g) C c) + 4 ≤
      #(singles (stripA g x) (stripB g x) C) + 4 * #C := by
  let D := column (Subgroup.zpowers g) C c
  have d : InAxis g (band D c⁻¹) := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_band.mp ht
    exact (mem_column.mp ha).2
  have sub : band D c⁻¹ ⊆ band C c⁻¹ := image_mono (· * c⁻¹) column_subset
  have all : ∀ t ∈ band C c⁻¹, t ∈ Subgroup.zpowers g → t ∈ band D c⁻¹ := by
    intro t ht u
    obtain ⟨a,ha,rfl⟩ := mem_band.mp ht
    exact mem_band.mpr ⟨a,mem_column.mpr ⟨ha,u⟩,rfl⟩
  have count := h.strip_count h2 d sub all
  have ne : (band D c⁻¹).Nonempty :=
    ⟨c*c⁻¹,mem_band.mpr ⟨c,column_center _ hc,rfl⟩⟩
  have two := rim_large h2 h.axis_ne ne
  rw [singles_band,card_band,card_band,card_band] at count
  have bound : #D ≤ #C := card_le_card column_subset
  unfold D at *
  omega

theorem no_singles (bad : ¬ Triple A B C) : #(singles A B C) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨a,ha,b,hb,c,hc,rfl,k⟩ := mem_singles.mp ht
  exact bad ⟨a,ha,b,hb,c,hc,k⟩

theorem Beyond.strip_bound (h : Beyond g x) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple (stripA g x) (stripB g x) C) (hc : c ∈ C) :
    3 * #(column (Subgroup.zpowers g) C c) + 2 ≤ 2 * #C := by
  have count := h.strip_column h2 hc
  rw [no_singles bad] at count
  omega

#print axioms count_kept
#print axioms Beyond.strip_count
#print axioms Beyond.strip_column
#print axioms no_singles
#print axioms Beyond.strip_bound

end Kourovka.«20.12»
