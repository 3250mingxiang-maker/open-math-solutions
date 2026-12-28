/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mixed_ties
public import grid_count

/-!
# Kourovka 20.12. Counting a table with at most one additional edge
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- Two marked doubles and at most two rows available for every other
repetition, taken together. -/
structure ThinTable (A B : Finset G) (p q : G) : Prop where
  rows : ∀ t, Multiple A B t → #(rowSet A B t) = 2
  only : OneExtra A B p q

theorem Marking.thin (m : Marking A B C p q) (h2 : HasUniqueNProd 2 G)
    (bad : ¬ Triple A B C) (cb : #B = 3) (hc : C.Nonempty)
    (bound : ∀ K : Finset G,
      (∀ z ∈ K, ∃ t, Multiple A B t ∧ t ≠ p ∧ t ≠ q ∧ z ∈ rowSet A B t) → #K ≤ 2) :
    ThinTable A B p q := by
  refine ⟨?_,one_extra_of_bound h2 bad cb hc bound⟩
  intro t hit
  by_cases tp : t = p
  · rw [tp];exact m.left
  by_cases tq : t = q
  · rw [tq];exact m.right
  exact (bound _ (fun _ hz => ⟨t,hit,tp,tq,hz⟩)).antisymm hit.row_card

theorem ThinTable.bounds (d : ThinTable A B p q) (m : Marking A B C p q) :
    #(A*B) + 2 ≤ #A * #B ∧ #A * #B ≤ #(A*B) + 3 := by
  classical
  by_cases other : ∃ r, Multiple A B r ∧ r ≠ p ∧ r ≠ q
  · obtain ⟨r,mr,rp,rq⟩ := other
    let S : Finset G := {r,p,q}
    have mem : r ∈ A*B := by
      obtain ⟨a,ha,b,hb,_,_,_,_,_,e,_⟩ := mr
      exact mem_mul.mpr ⟨a,ha,b,hb,e⟩
    have sub : S ⊆ A*B := by
      simp only [S,insert_subset_iff,singleton_subset_iff]
      exact ⟨mem,m.first.1,m.second.1⟩
    have row (v : G) (hv : v ∈ A*B) :
        #(rowSet A B v) = 1 + (if v ∈ S then 1 else 0) := by
      by_cases h : v ∈ S
      · rw [ite_eq_left h]
        simp only [S,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact d.rows _ mr
        · exact m.left
        exact m.right
      rw [ite_eq_right h,row_single hv]
      intro hit
      simp only [S,mem_insert,mem_singleton,not_or] at h
      exact h.1 (d.only _ hit h.2.1 h.2.2 _ mr rp rq)
    have F : (A*B).filter (· ∈ S) = S := by
      ext v
      rw [mem_filter,and_iff_right_of_imp (fun h => sub h)]
    have e : #A * #B = #(A*B)+3 := by
      rw [cell_count, sum_congr rfl row, sum_add_distrib, sum_const,smul_eq_mul,Nat.mul_one,
        ← sum_filter,F,sum_const,smul_eq_mul,Nat.mul_one]
      simp [S,m.ne,rp,rq]
    omega
  have e : #A * #B = #(A*B)+2 := by
    apply m.num_products
    intro t hit
    by_contra! ne
    exact other ⟨t,hit,ne.1,ne.2⟩
  omega

theorem MixedRows.thin (d : MixedRows x y u C) (size : #C = 5)
    (m : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u)
    (k : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹ p q) :
    ThinTable C⁻¹ ({1,x,y} : Finset G)⁻¹ p q := by
  obtain ⟨l,r⟩ := d.letter_holes m
  apply k.thin d.up (fun h => d.bad (reverse_triple h)) (by rw [card_inv];exact d.size) (by simp)
  intro K extra
  have b := m.opposite_bound d.up d.bad d.full d.size d.last l r
    (three_distinct d.size rfl).2.2.symm k extra
  omega

theorem MixedRows.suffix_size (d : MixedRows x y u C) (size : #C = 5)
    (m : Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u)
    (k : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹ p q) :
    12 ≤ #(({1,x,y} : Finset G)*C) ∧ #(({1,x,y} : Finset G)*C) ≤ 13 := by
  have e := (d.thin size m k).bounds k
  rw [← mul_inv_rev,card_inv,card_inv,card_inv,d.size,size] at e
  omega

#print axioms Marking.thin
#print axioms ThinTable.bounds
#print axioms MixedRows.thin
#print axioms MixedRows.suffix_size

end Kourovka.«20.12»
