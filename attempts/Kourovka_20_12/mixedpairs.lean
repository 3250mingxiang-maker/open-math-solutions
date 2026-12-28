/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mixedstrip
public import endpoint_counts

/-!
# Kourovka 20.12. Distinct active suffixes and disjoint pairs in thin cyclic columns
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem Required.ratio (h : Required A B C i x) (k : Required A B C i y)
    (ht : t ∈ B*C) (u : UniqueMul A (B*C) i t) :
    ∃ a, ratioPair x y a ⊆ C ∧ x*a = t := by
  obtain ⟨a,ha,e⟩ := h.2 _ ht u
  obtain ⟨b,hb,f⟩ := k.2 _ ht u
  have p : y⁻¹*x*a = b := by rw [mul_assoc,e,← f,inv_mul_cancel_left]
  exact ⟨a,by simp [ratioPair,insert_subset_iff,ha,hb,p],e⟩

theorem MixedRows.square_pairs (d : MixedRows x y u C) (e : u = (x⁻¹*y)^2) (size : #C ≤ 5) :
    ∃ a b, a ≠ b ∧ ratioPair x y a ⊆ C ∧ ratioPair x y b ⊆ C := by
  obtain ⟨mr,p,q⟩ := d.crossed e
  obtain ⟨l,r⟩ := d.leaf_rows d.marked size mr p q
  have only := d.marked.extra_available d.bad d.full d.size mr p q l r d.marked.ne
  have m : Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} (1*1) := by
    rw [one_mul];exact d.marked.first.multiple d.bad
  have n : Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} (u*1) := by
    rw [mul_one];exact d.marked.second.multiple d.bad
  have xreq := collision_required d.bad d.size l.1 (by simp) m (by simp) d.grid.xne
  have yreq := collision_required d.bad d.size l.1 (by simp) m (by simp) d.grid.yne
  obtain ⟨s,hs,t,ht,ne,v,w⟩ := two_suffixes d.up d.bad d.size l r.1 only (by simp) n
  obtain ⟨a,ha,f⟩ := xreq.ratio yreq hs v
  obtain ⟨b,hb,g⟩ := xreq.ratio yreq ht w
  exact ⟨a,b,fun eq => ne (by rw [← f,← g,eq]),ha,hb⟩

theorem ratio_card (xy : x ≠ y) (a : G) : #(ratioPair x y a) = 2 := by
  have ne : a ≠ y⁻¹*x*a := fun h => xy.symm (inv_mul_eq_one.mp
    (mul_right_cancel (h.symm.trans (one_mul a).symm)))
  simp [ratioPair,ne]

theorem ratio_base (h2 : HasUniqueNProd 2 G) (xy : x ≠ y)
    (eq : ratioPair x y a = ratioPair x y b) : a = b := by
  by_contra ne
  have h : a ∈ ratioPair x y b := by rw [← eq];simp [ratioPair]
  have k : b ∈ ratioPair x y a := by rw [eq];simp [ratioPair]
  simp only [ratioPair,mem_insert,mem_singleton] at h k
  have out := positive_power_ne h2 (show y⁻¹*x ≠ 1 from fun e => xy.symm (inv_mul_eq_one.mp e))
    (show 0 < (2:ℕ) by decide)
  apply out
  apply mul_right_cancel (b := a)
  rw [pow_two,mul_assoc,← k.resolve_left (Ne.symm ne),← h.resolve_left ne,one_mul]

theorem ratio_column (xy : x ≠ y) (sub : ratioPair x y a ⊆ C)
    (bound : #(column (Subgroup.zpowers (x⁻¹*y)) C a) ≤ 2) :
    ratioPair x y a = column (Subgroup.zpowers (x⁻¹*y)) C a := by
  refine eq_of_subset_of_card_le ?_ (by rwa [ratio_card xy])
  intro i hi
  refine mem_column.mpr ⟨sub hi,?_⟩
  simp only [ratioPair,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · simp
  rw [mul_inv_cancel_right]
  simpa using (Subgroup.zpowers (x⁻¹*y)).inv_mem (Subgroup.mem_zpowers (x⁻¹*y))

theorem MixedRows.square_apart (d : MixedRows x y u C) (e : u = (x⁻¹*y)^2) (size : #C ≤ 5) :
    ∃ a b, Disjoint (ratioPair x y a) (ratioPair x y b) ∧ ratioPair x y a ∪ ratioPair x y b ⊆ C := by
  obtain ⟨a,b,ne,left,right⟩ := d.square_pairs e size
  have xy := (three_distinct d.size rfl).2.2
  have bound : ∀ c ∈ C, #(column (Subgroup.zpowers (x⁻¹*y)) C c) ≤ 2 := by
    intro c hc
    have f := d.square_density e hc
    omega
  have ha := ratio_column xy left (bound _ (left (by simp [ratioPair] : a ∈ _)))
  have hb := ratio_column xy right (bound _ (right (by simp [ratioPair] : b ∈ _)))
  refine ⟨a,b,?_,union_subset left right⟩
  rw [ha,hb]
  apply disjoint_left.mpr
  intro i hi hj
  exact ne (ratio_base d.up xy (ha.trans ((column_base hi).2.symm.trans
    ((column_base hj).2.trans hb.symm))))

#print axioms Required.ratio
#print axioms MixedRows.square_pairs
#print axioms ratio_card
#print axioms ratio_base
#print axioms ratio_column
#print axioms MixedRows.square_apart

end Kourovka.«20.12»
