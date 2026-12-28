/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ManyRows

/-!
# Interpolating the sums in the other parity

A polynomial on subset sums vanishing at nonempty even choices can be
corrected by a low-degree interpolation polynomial on the odd sums.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

variable {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]

/-- Ordinary value of the product of cuts on a point encoding a sum x. -/
def valCuts (D : Finset K) (x : K) : K := ∏ t ∈ D, 2*(t-x)

omit [DecidableEq K] in
theorem eval_valCuts (D : Finset K) (w y : ι → K) (x : K)
    (he : (∑ i, y i) + 2*x = ∑ i, w i) :
    eval y (testSums w D) = valCuts D x := by
  simp only [testSums,valCuts,map_prod,map_sub,map_sum,eval_X,eval_C,← he]
  exact prod_congr rfl fun _ _ => by ring

noncomputable def interpolate (w : ι → K) (D O : Finset K) : MvPolynomial ι K :=
  ∑ x ∈ O, C (valCuts D x / valCuts (O.erase x) x) * testSums w (O.erase x)

theorem interpolate_eval (h2 : (2 : K) ≠ 0) (w y : ι → K) (D O : Finset K)
    (x : K) (hx : x ∈ O) (he : (∑ i, y i) + 2*x = ∑ i, w i) :
    eval y (interpolate w D O) = eval y (testSums w D) := by
  rw [interpolate,map_sum,sum_eq_single_of_mem x hx]
  · have hv : valCuts (O.erase x) x ≠ 0 := by
      exact prod_ne_zero_iff.mpr (fun t ht =>
        mul_ne_zero h2 (sub_ne_zero.mpr (mem_erase.mp ht).1))
    rw [map_mul,eval_C,eval_valCuts _ w y x he,eval_valCuts _ w y x he,div_mul_cancel₀ _ hv]
  intro t _ ht
  rw [map_mul,testSums_vanish (mem_erase.mpr ⟨ht.symm,hx⟩) he,mul_zero]

theorem interpolate_degree (w : ι → K) (D O : Finset K) :
    (interpolate w D O).totalDegree ≤ O.card - 1 := by
  apply totalDegree_finsetSum_le
  intro x hx
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add,← card_erase_of_mem hx]
  exact testSums_degree _ _

/-- A corrected product of cuts for a single parity test. -/
noncomputable def corrected (w : ι → K) (R : Finset ι) (D O : Finset K) :
    MvPolynomial ι K :=
  C (2 * ∏ i ∈ R, w i) * testSums w D +
    ((∏ i ∈ R, X i) - C (∏ i ∈ R, w i)) * interpolate w D O

theorem corrected_mark (h2 : (2 : K) ≠ 0) (w : ι → K) (R : Finset ι)
    (D O : Finset K) (hz : 0 ∉ D) (hs : Separated R w) :
    eval w (corrected w R D O) ≠ 0 := by
  simp only [corrected,map_add,map_mul,eval_C,map_sub,map_prod,eval_X,sub_self,
    zero_mul,add_zero]
  exact mul_ne_zero (mul_ne_zero h2 (prod_ne_zero_iff.mpr
    fun _ hi => separated_ne_zero hs hi)) (testSums_mark h2 hz)

theorem corrected_degree (w : ι → K) (R : Finset ι) (D O : Finset K) :
    (corrected w R D O).totalDegree ≤
      if O = ∅ then D.card else max D.card (R.card + (O.card - 1)) := by
  have hP : (C (2 * ∏ i ∈ R, w i) * testSums w D).totalDegree ≤ D.card := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact testSums_degree _ _
  by_cases ho : O = ∅
  · simpa [corrected,ho,interpolate] using hP
  rw [ite_eq_right ho]
  apply (totalDegree_add _ _).trans
  refine max_le_max hP ((totalDegree_mul _ _).trans
    (Nat.add_le_add ?_ (interpolate_degree _ _ _)))
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_finsetProd _ _).trans (by simp)) (by rw [totalDegree_C]; omega)

theorem corrected_vanish (h2 : (2 : K) ≠ 0) (w y : ι → K) (R : Finset ι)
    (D O : Finset K) (n : ℕ) (x : K)
    (he : (∑ i, y i) + 2*x = ∑ i, w i)
    (hp : (∏ i ∈ R, y i) = (-1 : K)^n * ∏ i ∈ R, w i)
    (hm : x ∈ if Even n then D else O) :
    eval y (corrected w R D O) = 0 := by
  simp only [corrected,map_add,map_mul,eval_C,map_sub,map_prod,eval_X,hp,neg_one_pow_eq_ite]
  by_cases hn : Even n
  · rw [ite_eq_left hn] at hm ⊢
    rw [testSums_vanish hm he]
    ring
  · rw [ite_eq_right hn] at hm ⊢
    rw [interpolate_eval h2 w y D O x hm he]
    ring

/-- Nonempty choices in the prescribed parity give D, choices of the other
parity give O. Either the first bound has no parity loss or both sets meet
the common bound (including zero on the even side). -/
theorem parity_alternative [DecidableEq ι] (h2 : (2 : K) ≠ 0) (b : ι → Bool)
    (w : ι → K) (D O : Finset K) (hz : 0 ∉ D)
    (hs : ∀ x, Separated (row b x) w)
    (hm : ∀ (T : Bool → Finset ι), (∀ x, T x ⊆ row b x) → (∃ x, (T x).Nonempty) →
      (∑ x, ∑ i ∈ T x, w i) ∈ if Even (T true).card then D else O) :
    let a := (row b false).card
    let c := (row b true).card
    a*(a+1)+c*(c+1) ≤ 2*D.card + 2*c ∧
      (a*(a+1)+c*(c+1) ≤ 2*D.card ∨ a*(a+1)+c*(c+1)+2 ≤ 2*O.card + 2*c) := by
  let R := row b true
  have hmark : eval w (testSigns w R) ≠ 0 :=
    testSigns_mark h2 fun _ hi => separated_ne_zero (hs true) hi
  have he := many_rows b w (testSigns w R) D h2 hs hz hmark
    (by
      intro T hT hne y hy _ hne'
      have hev := testSigns_even hne' (hy true)
      simpa only [ite_eq_left hev] using hm T hT hne)
  have hc := many_rows b w (corrected w R D O) ∅ h2 hs (notMem_empty _)
    (corrected_mark h2 w R D O hz (hs true))
    (by
      intro T hT hne y hy es hr
      exact (hr (corrected_vanish h2 w y R D O _ _ es (hy true) (hm T hT hne))).elim)
  have ht := testSigns_degree w R
  have hd := corrected_degree w R D O
  simp only [Fintype.sum_bool,card_empty,R] at he hc ht hd
  dsimp only
  by_cases h : O = ∅
  · rw [ite_eq_left h] at hd
    omega
  · rw [ite_eq_right h] at hd
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    omega

#print axioms parity_alternative

#print axioms eval_valCuts
#print axioms interpolate_eval
#print axioms interpolate_degree
#print axioms corrected_mark
#print axioms corrected_degree
#print axioms corrected_vanish

end Arxiv.«2612.03591».Grid
