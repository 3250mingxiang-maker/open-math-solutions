/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import support_overlap
public import cover_selection

/-!
# Kourovka 20.12. A large marked support forces two sparse rows at the opposite cut
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

def SparseRow (A B C : Finset G) (a : G) :=
  ∀ p q, Active A B C p → Active A B C q →
    a ∈ rowSet A B p → a ∈ rowSet A B q → p = q

theorem unique_omission (size : #B ≤ #(rowSet A B p) + 1)
    (hi : i ∈ B) (hj : j ∈ B) (mi : ¬ Uses A B p i) (mj : ¬ Uses A B p j) : i = j := by
  by_contra ne
  have count : #(rowSet A B p) ≤ #(B \ {i,j}) := by
    apply card_le_card_of_injOn (fun a => a⁻¹*p)
    · intro a h
      obtain ⟨ha,b,hb,e⟩ := mem_rowSet.mp h
      change a⁻¹*p ∈ B \ {i,j}
      rw [← e,inv_mul_cancel_left]
      have out : b ≠ i := fun eq => mi ⟨hi,a,ha,eq ▸ e⟩
      have out' : b ≠ j := fun eq => mj ⟨hj,a,ha,eq ▸ e⟩
      simp [hb,out,out']
    exact fun _ _ _ _ e => inv_injective (mul_right_cancel e)
  have sub : ({i,j} : Finset G) ⊆ B := by simp [insert_subset_iff,singleton_subset_iff,hi,hj]
  have sz := card_sdiff_add_card_eq_card sub
  simp [ne] at sz
  omega

theorem contact_excludes (bad : ¬ Triple A B C)
    (u : UniqueMul (A*B) C p c) (act : Active C⁻¹ B⁻¹ A⁻¹ q)
    (e : c⁻¹ * i⁻¹ = q) : ¬ Uses A B p i := by
  intro use
  rw [← e] at act
  obtain ⟨d,hd,j,hj,ne,eq⟩ :=
    (act.multiple (fun h => bad (reverse_triple h))).other
  have back := congrArg Inv.inv eq
  simp only [mul_inv_rev,inv_inv] at back
  have same := ((use.free_cell u) (show j⁻¹ ∈ B by simpa using inv_mem_inv hj)
    (show d⁻¹ ∈ C by simpa using inv_mem_inv hd) back).2
  exact ne (by rw [← same,inv_inv])

theorem sparse_at_contact (bad : ¬ Triple A B C)
    (u : UniqueMul (A*B) C p c) (size : #B ≤ #(rowSet A B p) + 1) :
    SparseRow C⁻¹ B⁻¹ A⁻¹ c⁻¹ := by
  intro q r hq hr v w
  obtain ⟨_,i,hi,ei⟩ := mem_rowSet.mp v
  obtain ⟨_,j,hj,ej⟩ := mem_rowSet.mp w
  have ii : i⁻¹ ∈ B := by simpa using inv_mem_inv hi
  have jj : j⁻¹ ∈ B := by simpa using inv_mem_inv hj
  have eq := unique_omission size ii jj (contact_excludes bad u hq (by simpa using ei))
    (contact_excludes bad u hr (by simpa using ej))
  exact ei.symm.trans ((congrArg (c⁻¹ * ·) (inv_injective eq)).trans ej)

/-- If all marks avoiding one specified row occupy every other row,
they coincide. The two partners forced by avoidance are then distinct
rows at the other cut, each lying on at most one active label. -/
theorem two_sparse (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (size : #A = #B) (cb : 3 ≤ #B) (hc : C.Nonempty) (ha : a ∈ A)
    (full : ∀ p, Active A B C p → a ∉ rowSet A B p → #B ≤ #(rowSet A B p) + 1) :
    ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧ ∃ p, rowSet A B p = A.erase a ∧
      UniqueMul (A*B) C p c ∧ UniqueMul (A*B) C p d ∧
      SparseRow C⁻¹ B⁻¹ A⁻¹ c⁻¹ ∧ SparseRow C⁻¹ B⁻¹ A⁻¹ d⁻¹ := by
  have hb : B.Nonempty := card_pos.mp (by omega)
  have all {g e : G} (h : (g,e) ∈ grouped A B C) (avoid : avoids B a (g,e)) :
      rowSet A B g = A.erase a := by
    obtain ⟨hg,m,u⟩ := mem_grouped.mp h
    have out : a ∉ rowSet A B g := by
      intro hit
      obtain ⟨_,i,hi,eq⟩ := mem_rowSet.mp hit
      exact avoid i hi eq
    have bound := full _ ⟨hg,e,m,u⟩ out
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun k => out (k ▸ hx),rowSet_subset hx⟩
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨⟨p,c⟩,m,⟨q,d⟩,n,diff,l,r⟩ := two_avoiding h2 bad hb hc ha
  have f := all m l
  have g := all n r
  have same : p = q := by
    by_contra ne
    have k := shared_rows_bound h2 bad ⟨_,ha⟩ cb hc ne
    rw [f,g,inter_self,card_erase_of_mem ha] at k
    omega
  subst q
  obtain ⟨_,cc,u⟩ := mem_grouped.mp m
  obtain ⟨_,dc,v⟩ := mem_grouped.mp n
  have count : #B ≤ #(rowSet A B p) + 1 := by rw [f,card_erase_of_mem ha]; omega
  exact ⟨c,cc,d,dc,fun e => diff (by rw [e]),p,f,u,v,
    sparse_at_contact bad u count,sparse_at_contact bad v count⟩

#print axioms unique_omission
#print axioms contact_excludes
#print axioms sparse_at_contact
#print axioms two_sparse

end Kourovka.«20.12»
