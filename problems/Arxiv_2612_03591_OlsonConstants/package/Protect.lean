/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import OneStep

/-!
# Involutions and proper subgroups

For a free set containing i involutions, every new term increases
support by at least 2^i. If a deletion changes the generated group,
the two parts of the support are disjoint.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support
open scoped Pointwise symmDiff

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {C I : Finset G} {x : G}

theorem sums_mono (hi : I ⊆ C) : sums I id ⊆ sums C id := by
  intro z hz
  obtain ⟨T,ht,rfl⟩ := mem_sums.mp hz
  exact mem_sums.mpr ⟨_,ht.trans hi,rfl⟩

theorem sums_erased (hx : x ∈ C) :
    sums C id = sums (C.erase x) id ∪ shift (sums (C.erase x) id) x := by
  ext z
  rw [mem_union,mem_shift]
  constructor
  · intro h
    obtain ⟨T,ht,rfl⟩ := mem_sums.mp h
    by_cases hxt : x ∈ T
    · right
      refine mem_sums.mpr ⟨T.erase x,erase_subset_erase _ ht,?_⟩
      exact eq_sub_of_add_eq (sum_erase_add _ id hxt)
    · exact .inl (mem_sums.mpr ⟨_,subset_erase.mpr ⟨ht,hxt⟩,rfl⟩)
  · rintro (h|h)
    · exact sums_mono (erase_subset _ _) h
    obtain ⟨T,ht,he⟩ := mem_sums.mp h
    have hxt : x ∉ T := fun h => notMem_erase _ _ (ht h)
    refine mem_sums.mpr ⟨insert x T,insert_subset hx (ht.trans (erase_subset _ _)),?_⟩
    rw [sum_insert hxt,he,id_eq]
    abel

theorem negative_missing (ha : IsZeroSumFree C) (hx : x ∈ C) :
    -x ∉ sums (C.erase x) id := by
  intro h
  obtain ⟨T,ht,he⟩ := mem_sums.mp h
  have hxt : x ∉ T := fun h => notMem_erase _ _ (ht h)
  exact ha (insert x T) (insert_subset hx (ht.trans (erase_subset _ _))) (insert_nonempty _ _)
    (by rw [sum_insert hxt]; simpa using congrArg (x+·) he)

theorem flip_identity (hi : ∀ y ∈ I, y = -y) : signed I id = id := by
  funext y
  by_cases h : y ∈ I
  · exact (ite_eq_left h).trans (hi y h).symm
  · exact ite_eq_right h

theorem distinct_binary_sums (ha : IsZeroSumFree C) (hi : I ⊆ C)
    (hin : ∀ y ∈ I, y = -y) : (sums I id).card = 2^I.card := by
  rw [sums,card_image_of_injOn,card_powerset]
  intro S hs T ht h
  have htc := (mem_powerset.mp ht).trans hi
  apply (signing_iff htc id).mp _ _ ((mem_powerset.mp hs).trans hi) h
  rw [flip_identity (fun y hy => hin y (mem_powerset.mp ht hy))]
  exact ha

theorem binary_period (hi : I ⊆ C) (hin : ∀ y ∈ I, y = -y) {a b : G}
    (ha : a ∈ sums C id) (hb : b ∈ sums I id) : a-b ∈ sums C id := by
  obtain ⟨S,hs,rfl⟩ := mem_sums.mp ha
  obtain ⟨T,ht,rfl⟩ := mem_sums.mp hb
  have h : S ∆ T ⊆ C := symmDiff_subset_union.trans (union_subset hs (ht.trans hi))
  refine mem_sums.mpr ⟨_,h,?_⟩
  have he := signed_sum T (S ∆ T) id
  rwa [flip_identity (fun y hy => hin y (ht hy)),symmDiff_symmDiff_cancel_right] at he

theorem protected_gain (ha : IsZeroSumFree C) (hx : x ∈ C) (hi : I ⊆ C.erase x)
    (hin : ∀ y ∈ I, y = -y) :
    (sums (C.erase x) id).card + 2^I.card ≤ (sums C id).card := by
  have dis : Disjoint (shift (sums (C.erase x) id) x) (sums I id) := by
    rw [disjoint_left]
    intro z hz h
    have ht := binary_period hi hin (mem_shift.mp hz) h
    exact negative_missing ha hx (by simpa using ht)
  have sub : shift (sums (C.erase x) id) x ∪ sums I id ⊆ sums C id := by
    rw [sums_erased hx]
    exact union_subset subset_union_right ((sums_mono hi).trans subset_union_left)
  have h := card_le_card sub
  rwa [card_union_of_disjoint dis,shift_card,distinct_binary_sums ha (hi.trans (erase_subset _ _)) hin] at h

theorem protected_bound (ha : IsZeroSumFree C) (hi : I ⊆ C) (hin : ∀ y ∈ I, y = -y) :
    2^I.card * (C.card - I.card + 1) ≤ (sums C id).card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases h : C ⊆ I
    · have he := Subset.antisymm h hi
      subst C
      rw [distinct_binary_sums ha (Subset.refl _) hin,Nat.sub_self,zero_add,mul_one]
    obtain ⟨x,hx,hxi⟩ := not_subset.mp h
    have he : I ⊆ C.erase x := subset_erase.mpr ⟨hi,hxi⟩
    have hf : IsZeroSumFree (C.erase x) := fun _ h => ha _ (h.trans (erase_subset _ _))
    have h₁ := ih _ (erase_ssubset hx) hf he
    have e : C.card-I.card+1 = ((C.erase x).card-I.card+1)+1 := by
      have := card_le_card he
      rw [card_erase_of_mem hx] at this ⊢
      have := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
      omega
    rw [e,mul_add,mul_one]
    exact (Nat.add_le_add_right h₁ _).trans (protected_gain ha hx he hin)

theorem involution_budget (ha : IsZeroSumFree C) :
    2^(involutions C).card * (C.card - (involutions C).card + 1) ≤ (sums C id).card :=
  protected_bound ha (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)

#print axioms sums_mono
#print axioms sums_erased
#print axioms negative_missing
#print axioms flip_identity
#print axioms distinct_binary_sums
#print axioms binary_period
#print axioms protected_gain
#print axioms protected_bound
#print axioms involution_budget


theorem sum_in_group (L : AddSubgroup G) (sub : (C : Set G) ⊆ L)
    {z : G} (hz : z ∈ sums C id) : z ∈ L := by
  obtain ⟨S,hs,rfl⟩ := mem_sums.mp hz
  exact L.sum_mem fun y hy => sub (hs hy)

theorem proper_halving (hx : x ∈ C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (proper : AddSubgroup.closure (C.erase x : Set G) ≠ ⊤) :
    (sums C id).card = 2*(sums (C.erase x) id).card := by
  let L := AddSubgroup.closure (C.erase x : Set G)
  have hL : (C.erase x : Set G) ⊆ L := AddSubgroup.subset_closure
  have h : x ∉ L := by
    intro hm
    apply proper
    apply top_unique
    rw [← gen]
    refine (AddSubgroup.closure_le _).mpr ?_
    intro y hy
    by_cases e : y = x
    · subst y
      exact hm
    · exact hL (mem_erase.mpr ⟨e,hy⟩)
  have dis : Disjoint (sums (C.erase x) id) (shift (sums (C.erase x) id) x) := by
    rw [disjoint_left]
    intro z hz hz'
    have e := L.sub_mem (sum_in_group L hL hz) (sum_in_group L hL (mem_shift.mp hz'))
    exact h (by simpa using e)
  rw [sums_erased hx, card_union_of_disjoint dis, shift_card, two_mul]

#print axioms sum_in_group
#print axioms proper_halving


end Arxiv.«2612.03591».Growth
