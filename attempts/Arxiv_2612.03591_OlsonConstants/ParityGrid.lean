/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SignBalance
public import RowCost

/-!
# The character projection on the grid of signed rows
-/

@[expose] public section

namespace Arxiv.«2612.03591».Parity

open Finset MvPolynomial Grid

variable {I K ι : Type*} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
  [Fintype ι]

noncomputable def project (D : Finset (V I)) (a : Finset I)
    (b : ι → V I) (w : ι → K) : MvPolynomial ι K :=
  ∑ t ∈ (univ : Finset I).powerset,
    C (factor K D t) * rowFactor b w (charged K D a t)

theorem project_mark (D : Finset (V I)) (a : Finset I) (b : ι → V I) (w : ι → K)
    (hf : IsZeroSumFree D) (h2 : (2 : K) ≠ 0) (hs : ∀ x, Separated (row b x) w) :
    eval w (project D a b w) ≠ 0 := by
  have he (U : Finset (V I)) : eval w (rowFactor b w U) = ∏ x, ∏ i ∈ row b x, w i := by
    simpa using rowFactor_eval b w w U (fun _ => 1) (by simp)
  simp only [project,map_sum,map_mul,eval_C,he, ← sum_mul,constant_mass D hf]
  apply mul_ne_zero (pow_ne_zero _ h2)
  simp only [prod_ne_zero_iff]
  exact fun x _ i hi => separated_ne_zero (hs x) hi

private theorem charged_prod (D : Finset (V I)) (a t : Finset I) (n : V I → ℕ) :
    (∏ x ∈ charged K D a t, (-1 : K)^(n x)) =
      (∏ x, (flip K D a x)^(n x)) * chi K t (∑ x, n x • x) := by
  rw [charged,prod_filter,chi_sum]
  simp only [chi_nsmul, ← prod_mul_distrib]
  apply prod_congr rfl
  intro x _
  have he : (flip K D a x * chi K t x)^2 = 1 := by
    rw [mul_pow,flip_sq,chi_sq,one_mul]
  rw [← mul_pow]
  split
  · next h => rw [h]
  · next h => rw [(sq_eq_one_iff.mp he).resolve_right h,one_pow]

theorem project_vanish (D : Finset (V I)) (a : Finset I) (b : ι → V I) (w y : ι → K)
    (n : V I → ℕ) (hn : ∀ x, (∏ i ∈ row b x, y i) =
      (-1 : K)^(n x) * ∏ i ∈ row b x, w i)
    (hz : ∀ B ⊆ D, (∑ x ∈ B, x) + (∑ x, n x • x) ≠ 0) :
    eval y (project D a b w) = 0 := by
  let u := ∏ x, flip K D a x ^ n x
  let v := ∏ x, ∏ i ∈ row b x, w i
  let z := ∑ x, n x • x
  have he (t : Finset I) :
      eval y (C (factor K D t) * rowFactor b w (charged K D a t)) =
        (factor K D t * chi K t z) * (u * v) := by
    rw [map_mul, eval_C, rowFactor_eval b w y _ (fun x => (-1 : K)^n x) hn,
      charged_prod]
    unfold u v z
    ring
  simp only [project,map_sum,he,← sum_mul]
  rw [filtered_mass D z hz,zero_mul]

theorem project_degree (D : Finset (V I)) (h2 : (2 : K) ≠ 0) (a : Finset I)
    (ha : ∀ x ∈ D, chi K a x = -1) (b : ι → V I) (w : ι → K) :
    ∃ U : Finset (V I), 2*(U.card+D.card) ≤ Fintype.card (V I) ∧
      (project D a b w).totalDegree ≤ ∑ x ∈ U, (row b x).card := by
  let Cands := (univ : Finset I).powerset.filter (fun t => factor K D t ≠ 0)
  have hn : Cands.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨empty_mem_powerset _,?_⟩⟩
    simpa [factor,chi,one_add_one_eq_two] using pow_ne_zero D.card h2
  obtain ⟨s,hs,hmax⟩ := exists_max_image Cands
    (fun t => ∑ x ∈ charged K D a t, (row b x).card) hn
  refine ⟨charged K D a s, charge_bound D h2 a s ha (mem_filter.mp hs).2,?_⟩
  unfold project
  refine totalDegree_finsetSum_le fun t ht => ?_
  by_cases h : factor K D t = 0
  · simp [h]
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (rowFactor_degree b w _).trans (hmax t (mem_filter.mpr ⟨ht,h⟩))

/-- Any nonempty choice with total binary sum repairable by the positions D
is assumed to have its field sum in the forbidden set E. -/
theorem indexed_slope [DecidableEq ι] (D : Finset (V I)) (h2 : (2 : K) ≠ 0)
    (hf : IsZeroSumFree D) (b : ι → V I) (w : ι → K)
    (hs : ∀ x, Separated (row b x) w) (E : Finset K) (hz : 0 ∉ E)
    (he : ∀ (T : V I → Finset ι), (∀ x, T x ⊆ row b x) → (∃ x, (T x).Nonempty) →
      ∀ B ⊆ D, (∑ x ∈ B, x) + (∑ x, (T x).card • x) = 0 →
        (∑ x, ∑ i ∈ T x, w i) ∈ E) (e : ℕ) :
    2*e*(Fintype.card ι + D.card) ≤ Fintype.card (V I)*(e*e) + 2*E.card := by
  obtain ⟨a,ha⟩ := reverse_char D h2 hf
  have ht (T : V I → Finset ι) (hT : ∀ x, T x ⊆ row b x) (hne : ∃ x, (T x).Nonempty)
      (y : ι → K) (hy : ∀ x, (∏ i ∈ row b x, y i) =
        (-1 : K)^(T x).card * ∏ i ∈ row b x, w i) (hn : eval y (project D a b w) ≠ 0) :
      (∑ x, ∑ i ∈ T x, w i) ∈ E := by
    by_contra hm
    exact hn (project_vanish D a b w y (fun x => (T x).card) hy
      fun B hB eq => hm (he T hT hne B hB eq))
  have hc := many_rows b w (project D a b w) E h2 hs hz (project_mark D a b w hf h2 hs)
    (fun T hT hne y hy _ => ht T hT hne y hy)
  obtain ⟨U,hu,hdeg⟩ := project_degree D h2 a ha b w
  exact slope b U D.card E.card hu (hc.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ hdeg) _)) e

#print axioms project_mark
#print axioms charged_prod
#print axioms project_vanish
#print axioms project_degree
#print axioms indexed_slope

end Arxiv.«2612.03591».Parity
