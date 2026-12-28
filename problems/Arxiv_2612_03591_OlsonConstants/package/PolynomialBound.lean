/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SignedGrid

/-!
# Distinct sums of two rows, with an optional parity constraint

All positions within each row have different weights up to sign. The two
rows may share weights. Counting only choices of even size in the second
row costs one degree per position in that row.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

variable {ι K : Type*} [Field K] [Fintype ι]

noncomputable def testSums (w : ι → K) (D : Finset K) : MvPolynomial ι K :=
  ∏ x ∈ D, ((∑ i, X i) - C ((∑ i, w i) - 2*x))

theorem testSums_degree (w : ι → K) (D : Finset K) :
    (testSums w D).totalDegree ≤ D.card := by
  unfold testSums
  apply (totalDegree_finsetProd _ _).trans
  have hs : (∑ i, X i : MvPolynomial ι K).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le (fun i _ => (totalDegree_X i).le)
  have hh (x : K) :
      ((∑ i, X i) - C ((∑ i, w i) - 2*x) : MvPolynomial ι K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le hs (by rw [totalDegree_C]; omega))
  simpa using (sum_le_sum (s := D) (fun x _ => hh x))

theorem testSums_mark {w : ι → K} {D : Finset K} (h2 : (2 : K) ≠ 0) (hz : 0 ∉ D) :
    eval w (testSums w D) ≠ 0 := by
  simp only [testSums, map_prod, map_sub, map_sum, eval_X, eval_C, prod_ne_zero_iff,
    sub_sub_cancel]
  exact fun x hx => mul_ne_zero h2 (ne_of_mem_of_not_mem hx hz)

theorem testSums_vanish {w y : ι → K} {D : Finset K} {x : K}
    (hx : x ∈ D) (he : (∑ i, y i) + 2*x = ∑ i, w i) :
    eval y (testSums w D) = 0 := by
  rw [testSums, map_prod]
  apply prod_eq_zero hx
  rw [map_sub, map_sum, eval_C]
  simp only [eval_X, ← he, add_sub_cancel_right, sub_self]

omit [Fintype ι] in
noncomputable def testSigns (w : ι → K) (R : Finset ι) : MvPolynomial ι K :=
  (∏ i ∈ R, X i) + C (∏ i ∈ R, w i)

omit [Fintype ι] in
theorem testSigns_degree (w : ι → K) (R : Finset ι) :
    (testSigns w R).totalDegree ≤ R.card := by
  unfold testSigns
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_finsetProd _ _).trans (by simp)) (by rw [totalDegree_C]; omega)

omit [Fintype ι] in
theorem testSigns_mark {w : ι → K} {R : Finset ι} (h2 : (2 : K) ≠ 0)
    (hne : ∀ i ∈ R, w i ≠ 0) : eval w (testSigns w R) ≠ 0 := by
  simp only [testSigns, map_add, map_prod, eval_X, eval_C, ← two_mul]
  exact mul_ne_zero h2 (prod_ne_zero_iff.mpr hne)

omit [Fintype ι] in
theorem testSigns_even {w y : ι → K} {R : Finset ι} {m : ℕ}
    (h : eval y (testSigns w R) ≠ 0)
    (he : (∏ i ∈ R, y i) = (-1 : K)^m * ∏ i ∈ R, w i) :
    Even m := by
  by_contra hn
  apply h
  simp only [testSigns, map_add, map_prod, eval_X, eval_C, he, neg_one_pow_eq_ite,
    ite_eq_right hn, neg_one_mul, neg_add_cancel]

variable [DecidableEq ι] [DecidableEq K]

/-- Distinct sums in an odd-characteristic field. The set `D` may be any
upper bound on the nonempty admissible sums that excludes zero. -/
theorem two_rows (A : Finset ι) (w : ι → K) (parity : Bool) (D : Finset K)
    (h2 : (2 : K) ≠ 0) (ha : Separated A w) (hb : Separated Aᶜ w)
    (hz : 0 ∉ D)
    (hs : ∀ S ⊆ A, ∀ T ⊆ Aᶜ, (parity = true → Even T.card) →
      S.Nonempty ∨ T.Nonempty → (∑ i ∈ S, w i) + (∑ i ∈ T, w i) ∈ D) :
    A.card * (A.card+1) + Aᶜ.card * (Aᶜ.card+1) ≤
      2 * D.card + 2 * (if parity then Aᶜ.card else 0) := by
  let B := Aᶜ
  let R : Finset ι := if parity then B else ∅
  let r : ι → ℕ := fun i => (Fintype.equivFin ι i).val
  have hr : Function.Injective r := fun _ _ h =>
    (Fintype.equivFin ι).injective (Fin.ext h)
  let L (i : ι) := if i ∈ A then side A r w i else side B r w i
  have hlA (i : ι) (hi : i ∈ A) : L i = side A r w i := ite_eq_left hi
  have hlB (i : ι) (hi : i ∈ B) : L i = side B r w i := ite_eq_right (mem_compl.mp hi)
  have hw (i : ι) : w i ∈ L i := by
    by_cases hi : i ∈ A
    · rw [hlA i hi]; exact mark_mem _ _ _ _
    · rw [hlB i (mem_compl.mpr hi)]; exact mark_mem _ _ _ _
  let F : MvPolynomial ι K :=
    collision A r * collision B r * testSigns w R * testSums w D
  have hF : eval w F ≠ 0 := by
    have hR : R ⊆ B := by unfold R; split <;> simp
    simp only [F, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (collision_nonzero r ha)
      (collision_nonzero r hb)) (testSigns_mark h2 fun _ hi => separated_ne_zero hb (hR hi)))
      (testSums_mark h2 hz)
  have hu (y : ι → K) (hy : ∀ i, y i ∈ L i) (hf : eval y F ≠ 0) : y = w := by
    simp only [F, map_mul, ne_eq, mul_eq_zero, not_or] at hf
    obtain ⟨S,hSA,hsumA,_,hfixA⟩ := decode_row (w := w) (y := y) (S := A) hr
      (fun i hi => hlA i hi ▸ hy i) hf.1.1.1
    obtain ⟨T,hTB,hsumB,hprod,hfixB⟩ := decode_row (w := w) (y := y) (S := B) hr
      (fun i hi => hlB i hi ▸ hy i) hf.1.1.2
    have heven (hp : parity = true) : Even T.card := by
      have he : R = B := by simp [R,hp]
      exact testSigns_even (he ▸ hf.1.2 : eval y (testSigns w B) ≠ 0) hprod
    have hzero : ¬ (S.Nonempty ∨ T.Nonempty) := by
      intro hn
      apply hf.2
      apply testSums_vanish (hs S hSA T hTB heven hn)
      rw [← sum_add_sum_compl A y, ← sum_add_sum_compl A w, mul_add]
      change ((∑ i ∈ A, y i) + ∑ i ∈ B, y i) +
        (2*(∑ i ∈ S, w i) + 2*∑ i ∈ T, w i) =
        (∑ i ∈ A, w i) + ∑ i ∈ B, w i
      rw [add_add_add_comm, hsumA, hsumB]
    have hS := not_nonempty_iff_eq_empty.mp (not_or.mp hzero).1
    have hT := not_nonempty_iff_eq_empty.mp (not_or.mp hzero).2
    funext i
    by_cases hi : i ∈ A
    · exact hfixA hS i hi
    · exact hfixB hT i (mem_compl.mpr hi)
  have hmain := unique_degree L w hw F hF hu
  have hdeg : F.totalDegree ≤ 2*pairs A r + 2*pairs B r + R.card + D.card := by
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add
          (collision_degree _ _) (collision_degree _ _))) (testSigns_degree _ _)))
      (testSums_degree _ _))
  have hlenA : 2 * (∑ i ∈ A, ((L i).card-1)) = A.card * (A.card+1) + 4*pairs A r := by
    rw [sum_congr rfl (fun i hi => congrArg (fun s : Finset K => s.card-1) (hlA i hi))]
    exact side_total hr ha
  have hlenB : 2 * (∑ i ∈ B, ((L i).card-1)) = B.card * (B.card+1) + 4*pairs B r := by
    rw [sum_congr rfl (fun i hi => congrArg (fun s : Finset K => s.card-1) (hlB i hi))]
    exact side_total hr hb
  have hR : R.card = if parity then B.card else 0 := by unfold R; split <;> simp
  rw [← sum_add_sum_compl A] at hmain
  change A.card * (A.card+1) + B.card * (B.card+1) ≤
    2 * D.card + 2 * (if parity then B.card else 0)
  change (∑ i ∈ A, ((L i).card-1)) + (∑ i ∈ B, ((L i).card-1)) ≤ F.totalDegree at hmain
  omega

#print axioms testSums_degree
#print axioms testSums_mark
#print axioms testSums_vanish
#print axioms testSigns_degree
#print axioms testSigns_mark
#print axioms testSigns_even
#print axioms two_rows

end Arxiv.«2612.03591».Grid
