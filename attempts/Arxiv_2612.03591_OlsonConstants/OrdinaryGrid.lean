/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import GridShift
public import SignedGrid
public import Mathlib.Data.Finset.Powerset

/-!
# A Vandermonde test and restricted sums over a field

A marked representation can be counted without a characteristic bound.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

variable {K ι : Type*} [Field K] [Fintype ι]

noncomputable def vand (r : ι → ℕ) : MvPolynomial ι K :=
  ∏ i, ∏ j ∈ later univ r i, (X i - X j)

theorem vand_degree (r : ι → ℕ) :
    (vand r : MvPolynomial ι K).totalDegree ≤ pairs univ r := by
  unfold vand pairs
  apply (totalDegree_finsetProd _ _).trans
  apply sum_le_sum
  intro i _
  apply (totalDegree_finsetProd _ _).trans
  have hh (j : ι) : ((X i - X j) : MvPolynomial ι K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  simpa using (sum_le_sum (s := later univ r i) (fun j _ => hh j))

theorem vand_ne {r : ι → ℕ} (hr : Function.Injective r) (w : ι → K) :
    eval w (vand r) ≠ 0 ↔ Function.Injective w := by
  simp only [vand, map_prod, map_sub, eval_X, prod_ne_zero_iff, sub_ne_zero]
  constructor
  · intro h i j he
    rcases lt_trichotomy (r i) (r j) with hlt | heq | hgt
    · exact (h i (mem_univ _) j (mem_filter.mpr ⟨mem_univ _,hlt⟩) he).elim
    · exact hr heq
    · exact (h j (mem_univ _) i (mem_filter.mpr ⟨mem_univ _,hgt⟩) he.symm).elim
  · intro hw i _ j hj he
    exact (ne_of_lt (mem_filter.mp hj).2) (congrArg r (hw he))

noncomputable def restrictedTest (r : ι → ℕ) (D : Finset K) : MvPolynomial ι K :=
  vand r * cuts (∑ i, X i) D

theorem restrictedTest_degree (r : ι → ℕ) (D : Finset K) :
    (restrictedTest r D).totalDegree ≤ pairs univ r + D.card :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (vand_degree _)
    (cuts_degree (totalDegree_finsetSum_le (fun i _ => (totalDegree_X i).le)) _))

theorem restrictedTest_ne {r : ι → ℕ} (hr : Function.Injective r)
    (w : ι → K) (D : Finset K) :
    eval w (restrictedTest r D) ≠ 0 ↔ Function.Injective w ∧ (∑ i, w i) ∉ D := by
  rw [restrictedTest,map_mul,mul_ne_zero_iff,vand_ne hr]
  simp only [cuts,map_prod,map_sub,map_sum,eval_X,eval_C,prod_ne_zero_iff,sub_ne_zero]
  exact and_congr_right fun _ => ⟨fun h he => h _ he rfl,
    fun h _ hx he => h (he.symm ▸ hx)⟩

variable [DecidableEq K]

def restricted (A : Finset K) (k : ℕ) : Finset K :=
  (A.powersetCard k).image fun S => ∑ x ∈ S, x

theorem sum_mem_restricted {A : Finset K} {y : ι → K} (hy : ∀ i, y i ∈ A)
    (hinj : Function.Injective y) :
    (∑ i, y i) ∈ restricted A (Fintype.card ι) := by
  apply mem_image.mpr
  refine ⟨univ.image y, mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun i _ => hy i),?_⟩,?_⟩
  · rw [card_image_of_injective _ hinj,card_univ]
  · rw [sum_image hinj.injOn]

theorem restricted_marked (A R : Finset K) (hs : R ⊆ A)
    (hu : ∀ T ⊆ A, T.card = R.card → (∑ i ∈ T, i) = ∑ i ∈ R, i → T = R) :
    R.card * (A.card-R.card) < (restricted A R.card).card := by
  classical
  let r (i : R) := (Fintype.equivFin R i).val
  have hr : Function.Injective r := fun _ _ h =>
    (Fintype.equivFin R).injective (Fin.ext h)
  let w : R → K := Subtype.val
  have hw : Function.Injective w := Subtype.val_injective
  let L (i : R) := (insert i (later univ r i)).image w ∪ (A \ R)
  have start (i : R) : w i ∈ L i :=
    mem_union_left _ (mem_image_of_mem w (mem_insert_self _ _))
  have hlen : ∑ i, ((L i).card-1) = pairs univ r + R.card * (A.card-R.card) := by
    have each (i : R) : (L i).card-1 = (later univ r i).card + (A.card-R.card) := by
      have hd : Disjoint ((insert i (later univ r i)).image w) (A \ R) := by
        rw [disjoint_left]
        intro x hx hy
        obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact (mem_sdiff.mp hy).2 j.property
      unfold L
      rw [card_union_of_disjoint hd,card_image_of_injective _ hw,card_sdiff_of_subset hs,
        card_insert_of_notMem (by simp [later] : i ∉ later univ r i)]
      omega
    simp only [each,sum_add_distrib,pairs,sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
  let D := (restricted A R.card).erase (∑ i ∈ R, i)
  have h0 : eval w (restrictedTest r D) ≠ 0 :=
    (restrictedTest_ne hr w D).mpr ⟨hw,by
      have sw : (∑ i, w i) = ∑ i ∈ R, i := by
        rw [show (univ : Finset R) = R.attach by simp]
        exact Finset.sum_attach R (fun i => i)
      rw [sw]; exact notMem_erase _ _⟩
  have uniq (y : R → K) (hy : ∀ i, y i ∈ L i) (hf : eval y (restrictedTest r D) ≠ 0) :
      y = w := by
    obtain ⟨hyi,hyD⟩ := (restrictedTest_ne hr y D).mp hf
    have hya (i : R) : y i ∈ A := by
      rcases mem_union.mp (hy i) with h | h
      · obtain ⟨j,_,he⟩ := mem_image.mp h
        exact he ▸ hs j.property
      · exact (mem_sdiff.mp h).1
    have hh : (∑ i, y i) ∈ restricted A R.card := by
      simpa using sum_mem_restricted hya hyi
    have he : (∑ i, y i) = ∑ i ∈ R, i := by
      by_contra h
      exact hyD (mem_erase.mpr ⟨h,hh⟩)
    have him : univ.image y = R := hu _ (image_subset_iff.mpr fun i _ => hya i)
      (by rw [card_image_of_injective _ hyi,card_univ,Fintype.card_coe])
      (by rw [sum_image hyi.injOn]; exact he)
    have hym (i : R) : y i ∈ R := him ▸ mem_image_of_mem y (mem_univ i)
    let p : R → R := fun i => ⟨y i,hym i⟩
    have hp : Function.Injective p := fun _ _ he => hyi (congrArg Subtype.val he)
    have hle (i : R) : r i ≤ r (p i) := by
      rcases mem_union.mp (hy i) with h | h
      · obtain ⟨j,hj,hwj⟩ := mem_image.mp h
        have he : j = p i := Subtype.ext hwj
        rw [he] at hj
        rcases mem_insert.mp hj with h | h
        · rw [h]
        · exact (mem_filter.mp h).2.le
      · exact ((mem_sdiff.mp h).2 (hym i)).elim
    have heq : ∑ i, r i = ∑ i, r (p i) := by
      let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
      exact (Equiv.sum_comp e r).symm
    funext i
    exact congrArg w (hr ((sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq i
      (mem_univ _))).symm
  have h := unique_degree L w start (restrictedTest r D) h0 uniq
  rw [hlen] at h
  have hd : D.card + 1 = (restricted A R.card).card :=
    card_erase_add_one (mem_image.mpr ⟨R,mem_powersetCard.mpr ⟨hs,rfl⟩,rfl⟩)
  have hl := h.trans (restrictedTest_degree r D)
  omega

#print axioms vand_degree
#print axioms vand_ne
#print axioms restrictedTest_degree
#print axioms restrictedTest_ne
#print axioms sum_mem_restricted
#print axioms restricted_marked

end Arxiv.«2612.03591».Grid
