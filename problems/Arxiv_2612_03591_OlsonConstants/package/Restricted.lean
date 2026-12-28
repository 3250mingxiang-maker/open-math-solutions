/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import OrdinaryGrid
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Restricted sums in a prime cyclic group

For the Dias da Silva–Hamidoune inequality, use a model grid with
a prescribed total sum of its maxima. Only the point of maxima survives
the Vandermonde and the tests on the consecutive smaller sums.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

private def staircase (k : ℕ) := ∑ i ∈ range k, i

private theorem staircase_succ (k : ℕ) : staircase (k+1) = staircase k + k :=
  sum_range_succ _ _

private theorem pairs_fin (k : ℕ) :
    pairs univ (fun i : Fin k => i.val) = staircase k := by
  have hr (i : Fin k) : (univ.filter fun j : Fin k => j.val < i.val) = Iio i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def]
  have h₁ : pairs univ (fun i : Fin k => i.val) =
      ∑ i : Fin k, (univ.filter fun j : Fin k => j.val < i.val).card := by
    simp only [pairs,later,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [h₁]
  simp only [hr, Fin.card_Iio]
  exact Fin.sum_univ_eq_sum_range (fun i => i) k

private theorem distinct_floor (A : Finset ℕ) :
    staircase A.card ≤ ∑ i ∈ A, i := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    by_cases h : A.Nonempty
    · let a := A.max' h
      have hs : A ⊆ range (a+1) :=
        fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
      have hcard := card_le_card hs
      rw [card_range] at hcard
      have ha : a ∈ A := max'_mem _ _
      have he := card_erase_add_one ha
      have hsmall := ih (A.erase a) (erase_ssubset ha)
      rw [← he,staircase_succ,← sum_erase_add _ (fun i => i) ha]
      exact Nat.add_le_add hsmall (by omega)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [staircase]

private theorem choose_maxima (k t d : ℕ) (h : d ≤ k*t) :
    ∃ w : Fin k → ℕ, Function.Injective w ∧ (∀ i, w i < k+t) ∧
      ∑ i, w i = staircase k + d := by
  induction k generalizing t d with
  | zero =>
    have hd : d = 0 := by simpa using h
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [staircase,hd]⟩
  | succ k ih =>
    let b := min t d
    have hb : d-b ≤ k*b := by
      rw [Nat.succ_mul] at h
      by_cases hh : t ≤ d
      · rw [show b=t from min_eq_left hh]; omega
      · rw [show b=d from min_eq_right (by omega)]; omega
    obtain ⟨w,hw,hl,hs⟩ := ih b (d-b) hb
    let f : Fin (k+1) → ℕ := Fin.cons (k+b) w
    have f₀ : f 0 = k+b := Fin.cons_zero ..
    have f₁ (i : Fin k) : f (Fin.succ i) = w i := Fin.cons_succ ..
    have hbt : b ≤ t := min_le_left _ _
    have hbd : b ≤ d := min_le_right _ _
    refine ⟨f,?_,?_,?_⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact fun _ => rfl
      · rename_i j
        rw [f₀,f₁]
        exact fun he => ((hl j).ne he.symm).elim
      · rename_i i
        rw [f₁,f₀]
        exact fun he => ((hl i).ne he).elim
      · rename_i i j
        rw [f₁,f₁]
        exact fun he => congrArg Fin.succ (hw he)
    · intro i
      induction i using Fin.cases with
      | zero => rw [f₀]; omega
      | succ i => rw [f₁]; have := hl i; omega
    · rw [Fin.sum_univ_succ,f₀,show (∑ i : Fin k, f i.succ) = ∑ i, w i from
        sum_congr rfl (fun i _ => f₁ i),hs,staircase_succ]
      omega

variable {p : ℕ} [Fact p.Prime]

private def small (p d : ℕ) : Finset (ZMod p) :=
  (range (d+1)).image fun j : ℕ => (j : ZMod p)

private theorem small_mem {d : ℕ} (hd : d < p) (x : ZMod p) :
    x ∈ small p d ↔ x.val ≤ d := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp hj
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro hx
    exact mem_image.mpr ⟨x.val,mem_range.mpr (by omega),ZMod.natCast_zmod_val x⟩

private theorem small_card {d : ℕ} (hd : d < p) :
    (small p d).card = d+1 := by
  have hi : Set.InjOn (fun j : ℕ => (j : ZMod p)) (↑(range (d+1)) : Set ℕ) := by
    intro a ha b hb he
    have h₁ := mem_range.mp ha
    have h₂ := mem_range.mp hb
    have hh := congrArg ZMod.val he
    dsimp at hh
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hh
    exact hh
  rw [small,card_image_of_injOn hi,card_range]

private def steps (p b d : ℕ) : Finset (ZMod p) :=
  (range d).image fun j : ℕ => (b : ZMod p) + j

private theorem steps_card {d : ℕ} (hd : d < p) (b : ℕ) :
    (steps p b d).card = d := by
  have hi : Set.InjOn (fun j : ℕ => (b : ZMod p) + j) (↑(range d) : Set ℕ) := by
    intro a ha c hc he
    have h₁ := mem_range.mp ha
    have h₂ := mem_range.mp hc
    have hh := congrArg ZMod.val (add_left_cancel he)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hh
    exact hh
  rw [steps,card_image_of_injOn hi,card_range]

private theorem steps_miss {d : ℕ} (hd : d < p) (b : ℕ) :
    (b : ZMod p) + d ∉ steps p b d := by
  intro hh
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hh
  have hl := mem_range.mp hj
  have he := congrArg ZMod.val (add_left_cancel hj')
  rw [ZMod.val_natCast_of_lt (hl.trans hd), ZMod.val_natCast_of_lt hd] at he
  omega


/-- The Dias da Silva–Hamidoune restricted sumset estimate. -/
theorem restricted_card (A : Finset (ZMod p)) (k : ℕ) (hk : k ≤ A.card) :
    min p (k*(A.card-k)+1) ≤ (restricted A k).card := by
  let E := restricted A k
  let d := E.card
  obtain ⟨R,hR,hkR⟩ := exists_subset_card_eq hk
  have hEl : E.Nonempty :=
    ⟨_,mem_image.mpr ⟨R,mem_powersetCard.mpr ⟨hR,hkR⟩,rfl⟩⟩
  have hd : 0 < d := card_pos.mpr hEl
  by_contra! hfail
  have hp : d < p := hfail.trans_le (min_le_left _ _)
  have hcap : d ≤ k*(A.card-k) :=
    Nat.le_of_lt_succ (hfail.trans_le (min_le_right _ _))
  obtain ⟨w,hwi,hwl,hws⟩ := choose_maxima k (A.card-k) d hcap
  have hwA (i : Fin k) : w i < A.card := by have := hwl i; omega
  have hlt (i : Fin k) : w i < p := by
    have hh := card_le_univ A
    rw [ZMod.card] at hh
    exact (hwA i).trans_le hh
  let r (i : Fin k) := i.val
  have hr : Function.Injective r := fun _ _ he => Fin.ext he
  let a (i : Fin k) : ZMod p := w i
  let S (i : Fin k) := small p (w i)
  let D := steps p (staircase k) d
  have hD : D.card = d := steps_card hp _
  have hmem (i : Fin k) : a i ∈ S i :=
    (small_mem (hlt i) (a i)).mpr (ZMod.val_natCast_of_lt (hlt i)).le
  have hc : ∑ i, ((S i).card-1) = staircase k + d := by
    simpa only [S, fun i => small_card (hlt i),Nat.add_sub_cancel] using hws
  have hne : eval a (restrictedTest r D) ≠ 0 := by
    apply (restrictedTest_ne hr a D).mpr
    constructor
    · intro i j hij
      have := congrArg ZMod.val hij
      dsimp [a] at this
      rw [ZMod.val_natCast_of_lt (hlt i),ZMod.val_natCast_of_lt (hlt j)] at this
      exact hwi this
    · have hs : ∑ i, a i = (staircase k : ZMod p) + d := by
        unfold a
        rw [← Nat.cast_sum,hws,Nat.cast_add]
      rw [hs]
      exact steps_miss hp _
  have hu (y : Fin k → ZMod p) (hy : ∀ i, y i ∈ S i)
      (hne : eval y (restrictedTest r D) ≠ 0) : y = a := by
    obtain ⟨hyi,hyD⟩ := (restrictedTest_ne hr y D).mp hne
    have hval (i : Fin k) : (y i).val ≤ w i := (small_mem (hlt i) (y i)).mp (hy i)
    have hin : Function.Injective (fun i => (y i).val) :=
      fun _ _ he => hyi (ZMod.val_injective p he)
    have hlo : staircase k ≤ ∑ i, (y i).val := by
      have hh := distinct_floor (univ.image fun i => (y i).val)
      rw [sum_image hin.injOn,card_image_of_injective _ hin,card_univ,Fintype.card_fin] at hh
      exact hh
    by_contra hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hh : (y i).val < w i := lt_of_le_of_ne (hval i) (by
      intro he
      exact hi (ZMod.val_injective p (he.trans (ZMod.val_natCast_of_lt (hlt i)).symm)))
    have hhi := sum_lt_sum (s := univ) (fun j _ => hval j) ⟨i,mem_univ i,hh⟩
    let j := (∑ i, (y i).val)-staircase k
    have he : staircase k + j = ∑ i, (y i).val := by unfold j; omega
    apply hyD
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),
      by rw [← Nat.cast_add, he, Nat.cast_sum]; simp⟩
  choose T hsub hcard using fun i => exists_subset_card_eq (Nat.succ_le_of_lt (hwA i))
  have ht (i : Fin k) : (T i).card = (S i).card :=
    (hcard i).trans (small_card (hlt i)).symm
  have hg : (restrictedTest r E).totalDegree ≤ staircase k + d := by
    rw [← pairs_fin]
    exact restrictedTest_degree _ _
  have hl : (restrictedTest r D - restrictedTest r E).totalDegree < staircase k + d := by
    rw [restrictedTest,restrictedTest,← mul_sub]
    apply lt_of_le_of_lt (totalDegree_mul _ _)
    apply Nat.add_lt_add_of_le_of_lt
    · rw [← pairs_fin]
      exact vand_degree _
    · have h := cuts_change (L := ∑ i : Fin k, X i)
        (totalDegree_finsetSum_le fun i _ => (totalDegree_X i).le) D E hD (card_pos.mp (by omega))
      rwa [hD] at h
  obtain ⟨y,hy,hn⟩ := grid_shift S T a hmem ht _ _ hne hu _ hc hg hl
  obtain ⟨hi,hnot⟩ := (restrictedTest_ne hr y E).mp hn
  apply hnot
  simpa only [Fintype.card_fin] using sum_mem_restricted (fun i => hsub i (hy i)) hi


#print axioms restricted_card
#print axioms staircase_succ
#print axioms pairs_fin
#print axioms distinct_floor
#print axioms choose_maxima
#print axioms small_mem
#print axioms small_card
#print axioms steps_card
#print axioms steps_miss

end Arxiv.«2612.03591».Grid
