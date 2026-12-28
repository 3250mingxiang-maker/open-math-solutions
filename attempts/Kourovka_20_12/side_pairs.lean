/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fork_forms

/-!
# Kourovka 20.12. A one-sided product bound using grouped unique pairs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- Grouped pairs over a chosen set of rows. -/
noncomputable def sidePairs (A B C L : Finset G) : Finset (G × G) := by
  classical
  exact (L ×ˢ (B*C)).filter fun z => z.1 ∈ A ∧ UniqueMul A (B*C) z.1 z.2

theorem mem_sidePairs : (a,t) ∈ sidePairs A B C L ↔ a ∈ L ∧ RowSuffix A B C a t := by
  classical
  simp only [sidePairs,mem_filter,mem_product,RowSuffix]
  tauto

theorem side_pairs_total (eq : A = L ∪ R) (sep : Disjoint L R) (B C : Finset G) :
    #(sidePairs A B C L) + #(sidePairs A B C R) = #(grouped C⁻¹ B⁻¹ A⁻¹) := by
  have e : Disjoint (sidePairs A B C L) (sidePairs A B C R) := by
    apply disjoint_left.mpr
    rintro ⟨a,t⟩ h k
    exact disjoint_left.mp sep (mem_sidePairs.mp h).1 (mem_sidePairs.mp k).1
  rw [← card_union_of_disjoint e]
  apply card_bij (fun z _ => (z.2⁻¹,z.1⁻¹))
  · rintro ⟨a,t⟩ hz
    rcases mem_union.mp hz with h|h <;> exact row_to_grouped (mem_sidePairs.mp h).2
  · rintro ⟨a,t⟩ _ ⟨b,s⟩ _ f
    obtain ⟨i,j⟩ := Prod.mk.inj f
    exact Prod.ext (inv_injective j) (inv_injective i)
  · rintro ⟨p,q⟩ h
    have z := from_grouped h
    have a := z.1
    rw [eq] at a
    refine ⟨(q⁻¹,p⁻¹),?_,by simp⟩
    rcases mem_union.mp a with k|k
    · exact mem_union_left _ (mem_sidePairs.mpr ⟨k,z⟩)
    exact mem_union_right _ (mem_sidePairs.mpr ⟨k,z⟩)

theorem side_width (eq : A = L ∪ R) (B C : Finset G) :
    2 * #(L*(B*C)) ≤ #L * #(B*C) + #(L*(B*C) ∩ (R*(B*C))) + #(sidePairs A B C L) := by
  classical
  let T := B*C
  let D := L*T ∩ (R*T)
  let P := (sidePairs A B C L).image (fun z => z.1*z.2)
  have sub : L ⊆ A := by rw [eq];exact subset_union_left
  have outside (v : G) (hv : v ∈ L*T) (out : v ∉ D ∪ P) : Multiple L T v := by
    obtain ⟨a,ha,t,ht,f⟩ := mem_mul.mp hv
    by_contra no
    have k : UniqueMul A T a t := by
      intro b s hb hs g
      rw [eq] at hb
      rcases mem_union.mp hb with h|h
      · have j : b = a := by
          by_contra ne
          exact no ⟨b,h,s,hs,a,ha,t,ht,ne,g.trans f,f⟩
        exact ⟨j,mul_left_cancel (j ▸ g : a*s = a*t)⟩
      exact (out (mem_union_left _ (mem_inter.mpr
        ⟨hv,mem_mul.mpr ⟨b,h,s,hs,g.trans f⟩⟩))).elim
    exact out (mem_union_right _ (mem_image.mpr ⟨(a,t),mem_sidePairs.mpr
      ⟨ha,sub ha,ht,k⟩,f⟩))
  have two (v : G) (hv : v ∈ L*T) :
      2 ≤ #(rowSet L T v) + if v ∈ D ∪ P then 1 else 0 := by
    split_ifs with h
    · obtain ⟨a,ha,t,ht,e⟩ := mem_mul.mp hv
      have n := card_pos.mpr (show (rowSet L T v).Nonempty from
        ⟨a,mem_rowSet.mpr ⟨ha,t,ht,e⟩⟩)
      omega
    exact (outside v hv h).row_card
  have le := sum_le_sum two
  rw [sum_const,smul_eq_mul,mul_comm _ 2,sum_add_distrib,← cell_count,← sum_filter,
    sum_const,smul_eq_mul,Nat.mul_one] at le
  have a : #((L*T).filter (· ∈ D ∪ P)) ≤ #(D ∪ P) := card_le_card (fun _ k => (mem_filter.mp k).2)
  have b := card_union_le D P
  have c : #P ≤ #(sidePairs A B C L) := card_image_le
  change 2 * #(L*T) ≤ #L * #T + #D + #(sidePairs A B C L)
  omega

theorem side_transfer (h : ∀ a t, (a,t) ∈ sidePairs A B C L → t ∈ S)
    (inj : ∀ a b t, (a,t) ∈ sidePairs A B C L → (b,t) ∈ sidePairs A B C L → a = b) :
    #(sidePairs A B C L) ≤ #S := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨a,t⟩ k
    exact h _ _ k
  rintro ⟨a,t⟩ k ⟨b,s⟩ l (e : t = s)
  subst s
  exact Prod.ext (inj a b t k l) rfl

#print axioms mem_sidePairs
#print axioms side_pairs_total
#print axioms side_width
#print axioms side_transfer

end Kourovka.«20.12»
