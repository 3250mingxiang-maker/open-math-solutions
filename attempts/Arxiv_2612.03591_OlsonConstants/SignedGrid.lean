/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Grid

/-!
# A grid with signed labels

Within a row the nonzero weights are distinct up to sign. The negative
choices are unrestricted. The positive choices can only move to a later
label or retain the current one. This gives a unique ordering when all
chosen signs are positive, including in small positive characteristic.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

variable {ι K : Type*} [Field K]

/-- The positions in a row are distinct up to sign, and no weight is its own negative. -/
def Separated (S : Finset ι) (w : ι → K) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, (w i = w j → i = j) ∧ w i ≠ -w j

theorem separated_ne_zero {S : Finset ι} {w : ι → K} (h : Separated S w)
    {i : ι} (hi : i ∈ S) : w i ≠ 0 := by
  intro he
  exact (h i hi i hi).2 (by rw [he,neg_zero])

def later (S : Finset ι) (r : ι → ℕ) (i : ι) : Finset ι :=
  S.filter fun j => r i < r j

def pairs (S : Finset ι) (r : ι → ℕ) : ℕ := ∑ i ∈ S, (later S r i).card

private theorem double_count (S : Finset ι) {r : ι → ℕ} (hr : Function.Injective r) :
    2 * pairs S r + S.card = S.card * S.card := by
  classical
  let early (i : ι) := S.filter fun j => r j < r i
  have equi : ∑ i ∈ S, (early i).card = pairs S r := by
    simp only [early, pairs, later, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  have each (i : ι) (hi : i ∈ S) : (early i).card + (later S r i).card + 1 = S.card := by
    have he : (S.filter fun j => ¬ r j < r i) = insert i (later S r i) := by
      ext j
      simp only [mem_filter,mem_insert,later,not_lt]
      constructor
      · rintro ⟨hj,hij⟩
        rcases hij.eq_or_lt with he | hl
        · exact Or.inl (hr he.symm)
        · exact Or.inr ⟨hj,hl⟩
      · rintro (rfl | ⟨hj,hl⟩)
        · exact ⟨hi, le_rfl⟩
        · exact ⟨hj, hl.le⟩
    have hl : i ∉ later S r i := by simp [later]
    have ht := S.card_filter_add_card_filter_not (fun j => r j < r i)
    rw [he,card_insert_of_notMem hl] at ht
    exact (add_assoc _ _ _).trans ht
  have hh := sum_congr (s₁ := S) rfl each
  rw [sum_add_distrib, sum_add_distrib, equi] at hh
  simpa [two_mul,pairs] using hh

variable [DecidableEq ι] [DecidableEq K]

def side (S : Finset ι) (r : ι → ℕ) (w : ι → K) (i : ι) : Finset K :=
  (insert i (later S r i)).image w ∪ S.image fun j => -w j

theorem mark_mem (S : Finset ι) (r : ι → ℕ) (w : ι → K) (i : ι) :
    w i ∈ side S r w i :=
  mem_union_left _ (mem_image_of_mem w (mem_insert_self i _))

theorem side_total {S : Finset ι} {r : ι → ℕ} {w : ι → K}
    (hr : Function.Injective r) (hs : Separated S w) :
    2 * (∑ i ∈ S, ((side S r w i).card - 1)) =
      S.card * (S.card + 1) + 4 * pairs S r := by
  have each (i : ι) (hi : i ∈ S) :
      (side S r w i).card - 1 = (later S r i).card + S.card := by
    have ht : insert i (later S r i) ⊆ S :=
      insert_subset hi (filter_subset _ _)
    have hp : Set.InjOn w (↑(insert i (later S r i)) : Set ι) :=
      fun a ha b hb => (hs _ (ht ha) _ (ht hb)).1
    have hn : Set.InjOn (fun j => -w j) (↑S : Set ι) :=
      fun a ha b hb e => (hs _ ha _ hb).1 (neg_injective e)
    have hd : Disjoint ((insert i (later S r i)).image w) (S.image fun j => -w j) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,h⟩ := mem_image.mp hy
      exact (hs a (ht ha) b hb).2 h.symm
    rw [side,card_union_of_disjoint hd, card_image_of_injOn hp, card_image_of_injOn hn,
      card_insert_of_notMem (by simp [later] : i ∉ later S r i)]
    omega
  rw [sum_congr rfl each, sum_add_distrib, sum_const, smul_eq_mul, ← pairs]
  nlinarith [double_count S hr]

omit [DecidableEq ι] [DecidableEq K] in
noncomputable def collision (S : Finset ι) (r : ι → ℕ) : MvPolynomial ι K :=
  ∏ i ∈ S, ∏ j ∈ later S r i, (X i ^ 2 - X j ^ 2)

omit [DecidableEq ι] [DecidableEq K] in
theorem collision_degree (S : Finset ι) (r : ι → ℕ) :
    (collision S r : MvPolynomial ι K).totalDegree ≤ 2 * pairs S r := by
  unfold collision pairs
  apply (totalDegree_finsetProd _ _).trans
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => (totalDegree_finsetProd _ _).trans ?_
  have hh (j : ι) : ((X i ^ 2 - X j ^ 2) : MvPolynomial ι K).totalDegree ≤ 2 := by
    apply (totalDegree_sub _ _).trans
    exact max_le ((totalDegree_pow _ _).trans (by simp))
      ((totalDegree_pow _ _).trans (by simp))
  simpa [mul_comm] using (sum_le_sum (s := later S r i) (fun j _ => hh j))

omit [DecidableEq ι] [DecidableEq K] in
theorem collision_nonzero {S : Finset ι} (r : ι → ℕ) {w : ι → K} (hs : Separated S w) :
    eval w (collision S r) ≠ 0 := by
  simp only [collision, map_prod, map_sub, map_pow, eval_X, prod_ne_zero_iff]
  intro i hi j hj
  obtain ⟨hj, hlt⟩ := mem_filter.mp hj
  apply sub_ne_zero.mpr
  intro he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact (ne_of_lt hlt) (congrArg r ((hs i hi j hj).1 h))
  · exact (hs i hi j hj).2 h

omit [DecidableEq ι] [DecidableEq K] in
theorem collision_inj {S : Finset ι} {r : ι → ℕ} {y : ι → K}
    (hr : Function.Injective r) (h : eval y (collision S r) ≠ 0) :
    Set.InjOn (fun i => y i ^ 2) (↑S : Set ι) := by
  simp only [collision, map_prod, map_sub, map_pow, eval_X, prod_ne_zero_iff] at h
  intro i hi j hj he
  rcases lt_trichotomy (r i) (r j) with hlt | heq | hgt
  · exact False.elim (h i hi j (mem_filter.mpr ⟨hj,hlt⟩) (sub_eq_zero.mpr he))
  · exact hr heq
  · exact False.elim (h j hj i (mem_filter.mpr ⟨hi,hgt⟩) (sub_eq_zero.mpr he.symm))


/-- Decoding a grid point with distinct squared coordinates gives a subset of
the row. If no signs changed then the assignment is the marked point itself. -/
theorem decode_row {S : Finset ι} {r : ι → ℕ} {w y : ι → K}
    (hr : Function.Injective r)
    (hy : ∀ i ∈ S, y i ∈ side S r w i) (hc : eval y (collision S r) ≠ 0) :
    ∃ T ⊆ S, (∑ i ∈ S, y i) + 2 * ∑ i ∈ T, w i = ∑ i ∈ S, w i ∧
      (∏ i ∈ S, y i) = (-1 : K)^T.card * ∏ i ∈ S, w i ∧
      (T = ∅ → ∀ i ∈ S, y i = w i) := by
  have next (i : ι) : ∃ j, i ∈ S → j ∈ S ∧
      ((y i = w j ∧ r i ≤ r j) ∨ y i = -w j) := by
    by_cases hi : i ∈ S
    · rcases mem_union.mp (hy i hi) with h | h
      · obtain ⟨j,hj,he⟩ := mem_image.mp h
        rcases mem_insert.mp hj with rfl | hj
        · exact ⟨j,fun _ => ⟨hi,Or.inl ⟨he.symm,le_rfl⟩⟩⟩
        · obtain ⟨hj,hlt⟩ := mem_filter.mp hj
          exact ⟨j, fun _ => ⟨hj,Or.inl ⟨he.symm,hlt.le⟩⟩⟩
      · obtain ⟨j,hj,he⟩ := mem_image.mp h
        exact ⟨j, fun _ => ⟨hj,Or.inr he.symm⟩⟩
    · exact ⟨i,fun h => (hi h).elim⟩
  let p (i : ι) := Classical.choose (next i)
  have hp (i : ι) (hi : i ∈ S) : p i ∈ S ∧
      ((y i = w (p i) ∧ r i ≤ r (p i)) ∨ y i = -w (p i)) :=
    Classical.choose_spec (next i) hi
  have hsquare (i : ι) (hi : i ∈ S) : y i ^ 2 = (w (p i)) ^ 2 :=
    sq_eq_sq_iff_eq_or_eq_neg.mpr ((hp i hi).2.imp And.left id)
  have hinj : Set.InjOn p (↑S : Set ι) := by
    intro i hi j hj h
    exact collision_inj hr hc hi hj
      ((hsquare i hi).trans (by rw [h, ← hsquare j hj]))
  have he : S.image p = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i hi => (hp i hi).1) (card_image_of_injOn hinj).ge
  have reindex (f : ι → K) : ∑ i ∈ S, f i = ∑ i ∈ S, f (p i) := by
    calc
      _ = ∑ j ∈ S.image p, f j := by rw [he]
      _ = _ := sum_image hinj
  have repro : ∏ i ∈ S, w i = ∏ i ∈ S, w (p i) := by
    calc
      _ = ∏ j ∈ S.image p, w j := by rw [he]
      _ = _ := prod_image hinj
  let B := S.filter fun i => y i = -w (p i)
  have hB : B ⊆ S := filter_subset _ _
  have hIB : Set.InjOn p (↑B : Set ι) := hinj.mono hB
  refine ⟨B.image p, image_subset_iff.mpr (fun i hi => (hp i (hB hi)).1), ?_, ?_, ?_⟩
  · rw [reindex w, sum_image hIB, show B = S.filter _ from rfl,
      sum_filter, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    by_cases h : y i = -w (p i)
    · rw [ite_eq_left h, h]; ring
    · rw [ite_eq_right h, mul_zero, add_zero]
      exact ((hp i hi).2.resolve_right h).1
  · rw [card_image_of_injOn hIB, ← prod_const, repro]
    unfold B
    rw [prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro i hi
    by_cases h : y i = -w (p i)
    · rw [ite_eq_left h, h, neg_one_mul]
    · rw [ite_eq_right h, one_mul]
      exact ((hp i hi).2.resolve_right h).1
  · intro h
    have pos (i : ι) (hi : i ∈ S) : y i = w (p i) ∧ r i ≤ r (p i) := by
      apply (hp i hi).2.resolve_right
      intro hneg
      have hn : p i ∈ B.image p := mem_image_of_mem p (mem_filter.mpr ⟨hi,hneg⟩)
      rw [h] at hn
      exact notMem_empty _ hn
    have re : ∑ i ∈ S, r i = ∑ i ∈ S, r (p i) := by
      calc
        _ = ∑ j ∈ S.image p, r j := by rw [he]
        _ = _ := sum_image hinj
    intro i hi
    have hh := (sum_eq_sum_iff_of_le (fun a ha => (pos a ha).2)).mp re i hi
    exact (pos i hi).1.trans (congrArg w (hr hh).symm)

#print axioms separated_ne_zero
#print axioms double_count
#print axioms mark_mem
#print axioms side_total
#print axioms collision_degree
#print axioms collision_nonzero
#print axioms collision_inj
#print axioms decode_row

end Arxiv.«2612.03591».Grid
