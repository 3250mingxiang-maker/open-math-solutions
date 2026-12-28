/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ParityGrid

/-!
# Bounds for an elementary binary group times the additive group of a field
-/

@[expose] public section

namespace Arxiv.«2612.03591».Parity

open Finset Grid

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]

omit [Fintype I] [DecidableEq I] in
private theorem twice (x : V I) : x + x = 0 := by
  have h : ∀ y : ZMod 2, y+y=0 := by decide
  funext i
  exact h (x i)

omit [DecidableEq I] in
private theorem kernel_lift (A : Finset (V I × K)) (D : Finset (V I))
    (hd : ∀ x ∈ D, (x,(0 : K)) ∈ A) :
    ∃ S ⊆ A, S.card = D.card ∧ (∀ x ∈ S, x.2 = 0) ∧
      (∑ x ∈ S, x) = ((∑ x ∈ D, x), (0 : K)) := by
  let f : V I → V I × K := fun x => (x,0)
  have h : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  refine ⟨D.image f, image_subset_iff.mpr hd, card_image_of_injective _ h,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    rfl
  · rw [sum_image h.injOn]
    apply Prod.ext <;> simp [f,Prod.fst_sum,Prod.snd_sum]

omit [DecidableEq I] in
private theorem separated (h2 : (2 : K) ≠ 0) (A B : Finset (V I × K)) (hb : B ⊆ A)
    (hB : ∀ x ∈ B, x.2 ≠ 0) (hf : IsZeroSumFree A) (x : V I) :
    Separated (row (fun i : B => i.val.1) x) (fun i => i.val.2) := by
  intro i hi j hj
  have he : i.val.1 = j.val.1 := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  refine ⟨fun he' => Subtype.ext (Prod.ext he he'),?_⟩
  intro hn
  have hn' : i.val.2 + j.val.2 = 0 := eq_neg_iff_add_eq_zero.mp hn
  have hij : i.val ≠ j.val := by
    intro hij
    rw [← hij, ← two_mul] at hn'
    exact mul_ne_zero h2 (hB i.val i.property) hn'
  apply hf {i.val,j.val} (insert_subset (hb i.property) (singleton_subset_iff.mpr
    (hb j.property))) (insert_nonempty _ _)
  rw [sum_pair hij]
  exact Prod.ext (show i.val.1 + j.val.1 = 0 by rw [he,twice]) hn'

private theorem selected (B : Finset (V I × K)) (T : V I → Finset B)
    (hT : ∀ x, T x ⊆ row (fun i : B => i.val.1) x) (hne : ∃ x, (T x).Nonempty) :
    ∃ S ⊆ B, S.Nonempty ∧ (∑ i ∈ S, i) =
      ((∑ x, (T x).card • x), ∑ x, ∑ i ∈ T x, i.val.2) := by
  have hx (x : V I) (i : B) (hi : i ∈ T x) : i.val.1 = x := (mem_filter.mp (hT x hi)).2
  have hd : (↑(univ : Finset (V I)) : Set (V I)).PairwiseDisjoint T := by
    intro x _ y _ h
    exact disjoint_left.mpr fun i hi hj => h ((hx x i hi).symm.trans (hx y i hj))
  let U := univ.biUnion T
  have hu : U.Nonempty := by
    obtain ⟨x,i,hi⟩ := hne
    exact ⟨i,mem_biUnion.mpr ⟨x,mem_univ _,hi⟩⟩
  refine ⟨U.image Subtype.val,image_subset_iff.mpr (fun i _ => i.property),hu.image _,?_⟩
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
  unfold U
  rw [sum_biUnion hd]
  apply Prod.ext
  · simp only [Prod.fst_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl (fun i hi => hx x i hi),sum_const]
  · simp only [Prod.snd_sum]

variable [Fintype K]

/-- Every slope is allowed, also for groups of large binary rank. -/
theorem field_slope (h2 : (2 : K) ≠ 0) {A : Finset (V I × K)} (hf : IsZeroSumFree A)
    (e : ℕ) :
    2 * e * A.card ≤ Fintype.card (V I) * (e*e) + 2 * (Fintype.card K - 1) := by
  let D : Finset (V I) := univ.filter fun x => (x,(0 : K)) ∈ A
  let B := A.filter fun x => x.2 ≠ 0
  let E : Finset K := univ.erase 0
  have hh : B ⊆ A := filter_subset _ _
  have hz (x) (hx : x ∈ B) : x.2 ≠ 0 := (mem_filter.mp hx).2
  have hd (x) (hx : x ∈ D) : (x,(0 : K)) ∈ A := (mem_filter.mp hx).2
  have hfree : IsZeroSumFree D := by
    intro W hw hne he
    obtain ⟨S,hs,hc,_,heq⟩ := kernel_lift A W (fun x h => hd x (hw h))
    apply hf S hs (card_pos.mp (by rw [hc]; exact card_pos.mpr hne))
    rw [heq,he]
    rfl
  have hc : Fintype.card B + D.card = A.card := by
    let C := A.filter fun x => x.2 = 0
    have heq : D.image (fun x => (x,(0 : K))) = C := by
      ext x
      rcases x with ⟨x,y⟩
      simp [D,C]
      grind
    have hh' : C.card = D.card := by
      rw [← heq]
      exact card_image_of_injective _ fun _ _ he => congrArg Prod.fst he
    rw [Fintype.card_coe,← hh']
    exact (add_comm _ _).trans (card_filter_add_card_filter_not (s := A) (fun x => x.2 = 0))
  have he : E.card = Fintype.card K - 1 := by
    rw [show E = univ.erase 0 from rfl,card_erase_of_mem (mem_univ _),card_univ]
  rw [← hc, ← he]
  apply indexed_slope D h2 hfree (fun i : B => i.val.1) (fun i => i.val.2)
    (separated h2 A B hh hz hf) E (notMem_erase _ _)
  intro T hT hne W hw hcancel
  obtain ⟨S,hs,hS,heS⟩ := selected B T hT hne
  obtain ⟨U,hu,_,hU,heU⟩ := kernel_lift A W (fun x h => hd x (hw h))
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  intro ho
  have hdis : Disjoint U S := disjoint_left.mpr fun x h1 h2 => hz x (hs h2) (hU x h1)
  apply hf (U ∪ S) (union_subset hu (hs.trans hh)) (hS.mono subset_union_right)
  rw [sum_union hdis,heS,heU,ho]
  exact Prod.ext hcancel (zero_add _)

#print axioms twice
#print axioms kernel_lift
#print axioms separated
#print axioms selected
#print axioms field_slope

end Arxiv.«2612.03591».Parity
