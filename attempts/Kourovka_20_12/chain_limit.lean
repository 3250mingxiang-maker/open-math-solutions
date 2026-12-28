/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import side_limits

/-!
# Kourovka 20.12. With three parallel equalities neither side can reach eighteen
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem pair_supply (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (cb : #B = 3)
    (va : Available A B C a) (ha : a ∈ L) (hb : b ∈ A)
    (only : ∀ z, Available A B C z → z = a ∨ z = b)
    (hj : j ∈ B) (rb : Multiple A B (b*j)) :
    2 ≤ #(sidePairs A B C L) := by
  obtain ⟨s,hs,t,ht,ne,k,l⟩ := two_suffixes h2 bad cb va hb only hj rb
  have inc : ({(a,s),(a,t)} : Finset (G × G)) ⊆ sidePairs A B C L :=
    insert_subset_iff.mpr ⟨mem_sidePairs.mpr ⟨ha,va.1,hs,k⟩,
      singleton_subset_iff.mpr (mem_sidePairs.mpr ⟨ha,va.1,ht,l⟩)⟩
  simpa [ne] using card_le_card inc

theorem Twelve.small_chains (h : Twelve x y u C) (none : otherEnds x y C = ∅) :
    #(fiveGrid x y * C) ≤ 17 ∧ #(fiveGrid y x * C) ≤ 17 := by
  have d := h.mixed
  let A : Finset G := {1,x⁻¹,u,u*y⁻¹}
  let B : Finset G := {1,x,y}
  have only : ∀ z, Available A B C z → z = 1 ∨ z = u := by
    rintro z ⟨hz,s,hs,k⟩
    exact (d.only_ends none hz hs k).2
  obtain ⟨a,b,ab,ha,hb⟩ := two_available d.up d.bad d.full d.size d.last
  have va := only a ha
  have vb := only b hb
  have both : Available A B C 1 ∧ Available A B C u := by
    change Available A B C a at ha
    change Available A B C b at hb
    grind only
  have mp : Multiple A B (1*1) :=
    ⟨1,by simp [A],1,by simp [B],x⁻¹,by simp [A],x,by simp [B],
      (inv_ne_one.mpr d.grid.xne).symm,rfl,by simp⟩
  have mq : Multiple A B (u*1) := by
    have diff : u ≠ u*y⁻¹ := fun e => inv_ne_one.mpr d.grid.yne
      (mul_left_cancel (e.symm.trans (mul_one _).symm))
    exact ⟨u,by simp [A],1,by simp [B],u*y⁻¹,by simp [A],y,by simp [B],diff,rfl,by simp⟩
  exact h.bounds.small
    (pair_supply d.up d.bad d.size both.1 (by simp) both.2.1 only (by simp) mq)
    (pair_supply d.up d.bad d.size both.2 (by simp) both.1.1
      (fun z hz => (only z hz).symm) (by simp) mp)

theorem Twelve.extended (h : Twelve x y u C) (high : 18 ≤ #(fiveGrid y x * C)) :
    #(fiveGrid y x * C) = 18 ∧ #(leftPairs x y u C) = 1 ∧
      #(rightPairs x y u C) = 3 ∧ #(mixedContacts x y u C) = 9 ∧
      #(suffixProducts x y u C) = 4 ∧ #(fiveGrid x y * C) ≤ 17 :=
  h.bounds.large_right high

theorem Twelve.exact_inputs (h : Twelve x y u C) (high : 18 ≤ #(fiveGrid y x * C)) :
    #(mixedInputs x y u C) = 11 ∧ #(tiedEnds x y u C) = 1 := by
  have a := h.mixed.eleven h.size
  have b := h.mixed.two_spare h.privateBlock
  have c := (h.extended high).2.2.2.1
  have e : #(mixedInputs x y u C) = 11 := by omega
  refine ⟨e,?_⟩
  unfold mixedInputs at e
  rw [card_sdiff_of_subset (tied_subset x y u C),h.total] at e
  omega

#print axioms pair_supply
#print axioms Twelve.small_chains
#print axioms Twelve.extended
#print axioms Twelve.exact_inputs

end Kourovka.«20.12»
