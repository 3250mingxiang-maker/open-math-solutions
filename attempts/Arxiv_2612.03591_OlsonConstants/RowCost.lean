/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ManyRows

/-!
# A linear lower bound for the total contribution of signed rows
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

variable {ι K R : Type*} [Fintype ι] [Fintype R] [Field K] [DecidableEq R]

noncomputable def rowFactor (b : ι → R) (w : ι → K) (U : Finset R) :
    MvPolynomial ι K :=
  ∏ x, if x ∈ U then (∏ i ∈ row b x, X i) else C (∏ i ∈ row b x, w i)

theorem rowFactor_degree (b : ι → R) (w : ι → K) (U : Finset R) :
    (rowFactor b w U).totalDegree ≤ ∑ x ∈ U, (row b x).card := by
  have hu : U = univ.filter (fun x => x ∈ U) := by ext; simp
  unfold rowFactor
  apply (totalDegree_finsetProd _ _).trans
  conv_rhs => rw [hu,sum_filter]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx,ite_eq_left hx]
    exact (totalDegree_finsetProd _ _).trans (by simp)
  · rw [ite_eq_right hx,ite_eq_right hx,totalDegree_C]

theorem rowFactor_eval (b : ι → R) (w y : ι → K) (U : Finset R)
    (z : R → K) (hp : ∀ x, (∏ i ∈ row b x, y i) = z x * ∏ i ∈ row b x, w i) :
    eval y (rowFactor b w U) = (∏ x ∈ U, z x) * ∏ x, ∏ i ∈ row b x, w i := by
  have he : (∏ x ∈ U, z x) = ∏ x, if x ∈ U then z x else 1 := by
    rw [← prod_filter]
    simp
  rw [rowFactor,map_prod,he,← prod_mul_distrib]
  apply prod_congr rfl
  intro x _
  by_cases hx : x ∈ U
  · simp only [ite_eq_left hx,map_prod,eval_X,hp]
  · simp [hx]

private theorem gap (a e : ℕ) : a*a + e*e ≥ 2*e*a + e - a := by
  apply Nat.sub_le_iff_le_add.mpr
  rcases le_or_gt e a with h|h
  · nlinarith
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ e by omega)
    rw [hv]
    nlinarith

private theorem cost_entry (a e : ℕ) (r : Prop) [Decidable r] :
    2*e*a + e + 2*(if r then a else 0) ≤
      a*(a+1) + e*e + 2*e*(if r then 1 else 0) := by
  split
  · have hh := Nat.sub_le_iff_le_add.mp (gap e a)
    nlinarith
  · have hh := Nat.sub_le_iff_le_add.mp (gap a e)
    nlinarith

theorem slope (b : ι → R) (U : Finset R) (d p : ℕ)
    (hu : 2 * (U.card + d) ≤ Fintype.card R)
    (hc : (∑ x, (row b x).card * ((row b x).card+1)) ≤
      2*p + 2*(∑ x ∈ U, (row b x).card)) (e : ℕ) :
    2*e*(Fintype.card ι + d) ≤ Fintype.card R * (e*e) + 2*p := by
  have hs := sum_le_sum (s := univ)
    (fun x _ => cost_entry (row b x).card e (x ∈ U))
  have hh : (∑ x, if x ∈ U then (row b x).card else 0) = ∑ x ∈ U, (row b x).card := by
    rw [← sum_filter]
    simp
  have hk : (∑ x, if x ∈ U then 1 else 0 : ℕ) = U.card := by simp
  simp only [sum_add_distrib,← Finset.mul_sum,hh,hk,card_rows,sum_const,card_univ,
    smul_eq_mul] at hs
  nlinarith [Nat.mul_le_mul_right e hu]

#print axioms rowFactor_degree
#print axioms rowFactor_eval
#print axioms gap
#print axioms cost_entry
#print axioms slope

end Arxiv.«2612.03591».Grid
