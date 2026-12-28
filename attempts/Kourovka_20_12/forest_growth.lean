/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import paired_columns
public import support_overlap

/-!
The sharp additive constant in the four-edge bound.
-/
@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G}

theorem pair_gain (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) {x y : G} (xy : x ≠ y) :
    #A + 2 ≤ #(({x,y} : Finset G)*A) := by
  have h := first_domain_inv h2 bad ha hb hc (show x⁻¹*y ≠ 1 by
    intro e; exact xy (inv_mul_eq_one.mp e))
  have bound : #((({x} : Finset G)*A) ∩ ({y}*A)) ≤ #(StepDomain A⁻¹ (x⁻¹*y)) := by
    apply card_le_card_of_injOn (fun p => p⁻¹*x)
    · intro p hp
      obtain ⟨l,r⟩ := mem_inter.mp hp
      obtain ⟨u,hu,i,hi,e⟩ := mem_mul.mp l
      obtain ⟨v,hv,j,hj,f⟩ := mem_mul.mp r
      obtain rfl := mem_singleton.mp hu
      obtain rfl := mem_singleton.mp hv
      change p⁻¹*u ∈ StepDomain A⁻¹ (u⁻¹*v)
      apply mem_filter.mpr
      constructor
      · rw [← e,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
        exact inv_mem_inv hi
      · rw [mul_assoc,mul_inv_cancel_left,← f,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
        exact inv_mem_inv hj
    · exact fun _ _ _ _ e => inv_injective (mul_right_cancel e)
  have size := card_union_add_card_inter (({x} : Finset G)*A) ({y}*A)
  rw [card_singleton_mul,card_singleton_mul] at size
  rw [← singleton_union,union_mul]
  omega

theorem larger_sum (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hx : 2 ≤ #X) : #X + #A ≤ #(X*A) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases two : #X = 2
    · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
      rw [two,add_comm]
      exact pair_gain h2 bad ha hb hc ne
    obtain ⟨x,hx',a,h,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty
      (card_pos.mp (show 0 < #X by omega)) ha
    have cut := card_erase_add_one hx'
    have old := ih _ (erase_ssubset hx') (by omega)
    have lt : #(X.erase x*A) < #(X*A) := by
      apply card_lt_card
      refine ⟨mul_subset_mul (erase_subset _ _) (Subset.refl _),?_⟩
      intro sub
      obtain ⟨y,hy,b,hb',e⟩ := mem_mul.mp (sub (mul_mem_mul hx' h))
      exact (mem_erase.mp hy).1 (un (mem_erase.mp hy).2 hb' e).1
    omega

def SmallForest (A B : Finset G) : Prop :=
  ∀ E ⊆ A*B, E.Nonempty → (∀ p ∈ E, Multiple A B p) →
    #E ≤ 4 ∧ #E < #(incident A B E)

theorem forest_five_growth (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (hb : B.Nonempty) (hc : C.Nonempty)
    (tree : SmallForest A B) (hx : X.Nonempty) : 5 * #X + 7 ≤ 4 * #(X*A) := by
  have ha := card_pos.mp (show 0 < #A by omega)
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨g,hg,c,cc,un⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (hx.mul (ha.mul hb)) hc
    obtain ⟨small,lt⟩ := tree (source X (A*B) g) (filter_subset _ _) (source_nonempty hg)
      (fun _ hp => multiple_left bad (mem_source.mp hp).1 cc (source_unique un hp))
    obtain ⟨T,sub,ct,loss⟩ := source_delete X A B g
    have ne : T.Nonempty := card_pos.mp (by rw [ct]; exact card_pos.mpr (source_nonempty hg))
    have sz := card_sdiff_add_card_eq_card sub
    rcases (X \ T).eq_empty_or_nonempty with emp|rem
    · rw [emp,card_empty] at sz
      by_cases big : 2 ≤ #X
      · have hh := larger_sum h2 bad ha hb hc big
        omega
      · have hh : #A ≤ #(X*A) := card_le_card_mul_left hx
        omega
    · have old := ih _ (sdiff_ssubset sub ne) rem
      have budget := card_sdiff_add_card_eq_card
        (show (X \ T)*A ⊆ X*A from mul_subset_mul sdiff_subset (Subset.refl _))
      omega

#print axioms pair_gain
#print axioms larger_sum
#print axioms forest_five_growth
end Kourovka.«20.12»
