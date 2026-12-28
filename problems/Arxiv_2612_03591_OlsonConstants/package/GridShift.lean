/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Grid
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Changing the interpolation grid

A polynomial with one nonzero evaluation at the critical degree keeps
a nonzero evaluation after changing all the grid values and perturbing
the polynomial by terms of lower degree.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

variable {ι K : Type*} [Field K]

noncomputable def cuts (L : MvPolynomial ι K) (D : Finset K) : MvPolynomial ι K :=
  ∏ a ∈ D, (L - C a)

theorem cuts_degree {L : MvPolynomial ι K} (hl : L.totalDegree ≤ 1) (D : Finset K) :
    (cuts L D).totalDegree ≤ D.card := by
  unfold cuts
  apply (totalDegree_finsetProd _ _).trans
  have hh (a : K) : (L - C a).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le hl (by simp))
  simpa using (sum_le_sum (s := D) (fun a _ => hh a))

theorem cuts_X (i : ι) (D : Finset K) :
    cuts (X i) D ≠ 0 ∧ (cuts (X i) D).totalDegree = D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [cuts]
  | @insert a D ha ih =>
    have hd : (X i - C a).totalDegree = 1 := by
      rw [sub_eq_add_neg, ← map_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
      simp
    have hn : X i - C a ≠ 0 := by
      intro he
      rw [he,totalDegree_zero] at hd
      contradiction
    have hh : cuts (X i) (insert a D) = (X i - C a) * cuts (X i) D := prod_insert ha
    rw [hh, totalDegree_mul_of_isDomain hn ih.1, ih.2, hd, card_insert_of_notMem ha]
    exact ⟨mul_ne_zero hn ih.1, add_comm _ _⟩

theorem cuts_change {L : MvPolynomial ι K} (hl : L.totalDegree ≤ 1) (D E : Finset K)
    (he : D.card = E.card) (hd : D.Nonempty) :
    (cuts L D - cuts L E).totalDegree < D.card := by
  classical
  induction D using Finset.induction_on generalizing E with
  | empty => exact (not_nonempty_empty hd).elim
  | @insert a D ha ih =>
    rw [card_insert_of_notMem ha] at he ⊢
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < E.card by omega)
    let B := E.erase b
    have hbc : D.card = B.card := by
      rw [show B = E.erase b from rfl, card_erase_of_mem hb]; omega
    have h₁ : cuts L (insert a D) = (L-C a)*cuts L D := prod_insert ha
    have h₂ : cuts L E = (L-C b)*cuts L B := (mul_prod_erase _ _ hb).symm
    rw [h₁,h₂, show (L-C a)*cuts L D - (L-C b)*cuts L B =
      (L-C a)*(cuts L D-cuts L B) + (C b-C a)*cuts L B by ring]
    apply lt_of_le_of_lt (totalDegree_add _ _)
    rw [max_lt_iff]
    constructor
    · by_cases hh : D.Nonempty
      · have ht := ih B hbc hh
        have hx : (L-C a).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le hl (by simp))
        exact lt_of_le_of_lt (totalDegree_mul _ _) (by omega)
      · have hz : D = ∅ := not_nonempty_iff_eq_empty.mp hh
        have hbz : B = ∅ := card_eq_zero.mp (by rw [← hbc,hz,card_empty])
        simp [hz,hbz]
    · rw [← map_sub]
      exact lt_of_le_of_lt (totalDegree_mul _ _) (by
        rw [totalDegree_C,zero_add]
        have := cuts_degree hl B
        omega)


/-- Alon's first theorem lets one replace the linear factors of the vanishing
ideal by ones for another grid. At critical degree this forbids changing a
single nonzero evaluation into no nonzero evaluation by changing lower terms. -/
theorem grid_shift [Fintype ι] (S T : ι → Finset K) (w : ι → K)
    (hw : ∀ i, w i ∈ S i) (ht : ∀ i, (T i).card = (S i).card)
    (f g : MvPolynomial ι K) (hne : eval w f ≠ 0)
    (hu : ∀ y : ι → K, (∀ i, y i ∈ S i) → eval y f ≠ 0 → y = w)
    (d : ℕ) (hd : ∑ i, ((S i).card-1) = d) (hg : g.totalDegree ≤ d)
    (hl : (f-g).totalDegree < d) :
    ∃ y : ι → K, (∀ i, y i ∈ T i) ∧ eval y g ≠ 0 := by
  classical
  by_contra! hz
  have hn (i : ι) : (T i).Nonempty :=
    card_pos.mp ((ht i).symm ▸ card_pos.mpr ⟨_,hw i⟩)
  obtain ⟨a,ha,hform⟩ :=
    combinatorial_nullstellensatz_exists_linearCombination T hn g hz
  let e : MvPolynomial ι K := ∑ i ∈ a.support, a i * cuts (X i) (S i)
  have hlow : (g-e).totalDegree ≤ d-1 := by
    have he : g-e =
        ∑ i ∈ a.support, a i * (cuts (X i) (T i) - cuts (X i) (S i)) := by
      rw [hform, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [e,cuts,mul_sub,smul_eq_mul,sum_sub_distrib]
    rw [he]
    apply totalDegree_finsetSum_le
    intro i hi
    have hai : a i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hT := cuts_X i (T i)
    have h₁ : (cuts (X i) (T i) * a i).totalDegree ≤ d := (ha i).trans hg
    rw [totalDegree_mul_of_isDomain hT.1 hai, hT.2] at h₁
    have h₂ := cuts_change (L := X i) (by simp) (T i) (S i) (ht i) (hn i)
    exact (totalDegree_mul _ _).trans (by omega)
  have heval (y : ι → K) (hy : ∀ i, y i ∈ S i) : eval y e = 0 := by
    unfold e
    rw [map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_mul,cuts,map_prod,prod_eq_zero (hy i) (by simp),mul_zero]
  have hew : eval w (f-e) ≠ 0 := by rw [map_sub,heval w hw,sub_zero]; exact hne
  have hey (y : ι → K) (hy : ∀ i, y i ∈ S i) (h : eval y (f-e) ≠ 0) : y = w := by
    rw [map_sub,heval y hy,sub_zero] at h
    exact hu y hy h
  have hcrit := unique_degree S w hw (f-e) hew hey
  rw [hd,show f-e = (f-g)+(g-e) by ring] at hcrit
  have hsum := hcrit.trans (totalDegree_add _ _)
  omega

#print axioms cuts_degree
#print axioms cuts_X
#print axioms cuts_change
#print axioms grid_shift

end Arxiv.«2612.03591».Grid
