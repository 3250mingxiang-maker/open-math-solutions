/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A single nonzero evaluation on a finite grid

The indicator of a single grid point has maximum possible total degree
after reduction in the grid coordinates. We use the Combinatorial
Nullstellensatz to prove the needed inequality without reducing the polynomial.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

variable {ι K : Type*} [Field K]

private theorem product_top (E : Finset (Σ _ : ι, K)) :
    let f : MvPolynomial ι K := ∏ a ∈ E, (X a.1 - C a.2)
    let t := ∑ a ∈ E, Finsupp.single a.1 (1 : ℕ)
    t.degree = E.card ∧ f.totalDegree ≤ E.card ∧ f.coeff t = 1 := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    dsimp only
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha]
    rcases ih with ⟨hd,hle,hc⟩
    refine ⟨by rw [map_add, Finsupp.degree_single, hd, add_comm], ?_, ?_⟩
    · apply (totalDegree_mul _ _).trans
      have hz : (X a.1 - C a.2).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (by simp)
      omega
    · rw [sub_mul, coeff_sub, coeff_X_mul, hc, coeff_C_mul]
      have hh : (∏ a ∈ E, (X a.1 - C a.2) : MvPolynomial ι K).coeff
          (Finsupp.single a.1 1 + ∑ a ∈ E, Finsupp.single a.1 1) = 0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        rw [← Finsupp.degree_apply, map_add, Finsupp.degree_single, hd]
        omega
      rw [hh, mul_zero, sub_zero]

/-- A polynomial that is nonzero at exactly one grid point must have total degree
at least the sum of the side lengths minus one per coordinate. -/
theorem unique_degree [Fintype ι] (S : ι → Finset K) (w : ι → K)
    (hw : ∀ i, w i ∈ S i) (f : MvPolynomial ι K) (hne : eval w f ≠ 0)
    (hu : ∀ y : ι → K, (∀ i, y i ∈ S i) → eval y f ≠ 0 → y = w) :
    ∑ i, ((S i).card - 1) ≤ f.totalDegree := by
  classical
  let E := univ.sigma (fun i => (S i).erase (w i))
  let g : MvPolynomial ι K := ∏ a ∈ E, (X a.1 - C a.2)
  let t := ∑ a ∈ E, Finsupp.single a.1 (1 : ℕ)
  have ht (i : ι) : t i = (S i).card - 1 := by
    simp [t, E, sum_sigma, Finsupp.finsetSum_apply, Finsupp.single_apply,
      card_erase_of_mem (hw i)]
  have hg : eval w g ≠ 0 := by
    unfold g
    rw [map_prod]
    refine prod_ne_zero_iff.mpr ?_
    intro a ha
    rw [map_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (mem_erase.mp (mem_sigma.mp ha).2).1.symm
  have hg0 (y : ι → K) (hy : ∀ i, y i ∈ S i) (hw' : y ≠ w) : eval y g = 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw'
    unfold g
    rw [map_prod]
    exact prod_eq_zero (mem_sigma.mpr ⟨mem_univ i,mem_erase.mpr ⟨hi,hy i⟩⟩ :
      (⟨i,y i⟩ : Σ _ : ι, K) ∈ E) (by simp)
  obtain ⟨hd, hgd, hgt⟩ : t.degree = E.card ∧ g.totalDegree ≤ E.card ∧ g.coeff t = 1 :=
    product_top E
  have he : E.card = ∑ i, ((S i).card - 1) := by
    simp [E, card_sigma, fun i => card_erase_of_mem (hw i)]
  rw [← he]
  by_contra! hl
  let F := C (eval w f) * g - C (eval w g) * f
  have hft : f.coeff t = 0 :=
    coeff_eq_zero_of_totalDegree_lt (show f.totalDegree < t.degree from hd.symm ▸ hl)
  have hFt : F.coeff t ≠ 0 := by
    simp [F,hgt,hft,hne]
  have hFd : F.totalDegree = t.degree := by
    refine le_antisymm ?_ (le_totalDegree (mem_support_iff.mpr hFt))
    rw [hd]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simpa using hgd)
    · exact (totalDegree_mul _ _).trans (by simpa using hl.le)
  obtain ⟨y,hy,hn⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero F t hFt hFd S
    (fun i => by rw [ht]; have := card_pos.mpr (show (S i).Nonempty from ⟨_, hw i⟩); omega)
  apply hn
  by_cases hyw : y = w
  · subst y
    simp [F,mul_comm]
  · have hf : eval y f = 0 := by by_contra h; exact hyw (hu y hy h)
    simp [F, hg0 y hy hyw, hf]

#print axioms product_top
#print axioms unique_degree

end Arxiv.«2612.03591».Grid
