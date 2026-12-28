/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Moment

/-!
# Fourier bounds for a finite set

We work with unnormalized sums. Character orthogonality gives the second
and fourth moment identities by direct counting. The variance estimate
uses only the largest nonprincipal Fourier coefficient.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Moment

open Finset Support
open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem expand_sq (X : Finset G) (w : G → ℝ) (ψ : AddChar G ℂ) :
    ((‖∑ x ∈ X, (w x : ℂ) * ψ x‖^2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ y ∈ X, (w x : ℂ) * w y * ψ (x-y) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj, map_mul, Complex.conj_ofReal]
  ring

theorem parseval_weighted (X : Finset G) (w : G → ℝ) :
    (∑ ψ : AddChar G ℂ, ‖∑ x ∈ X, (w x : ℂ) * ψ x‖^2) =
      Fintype.card G * ∑ x ∈ X, (w x)^2 := by
  classical
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [expand_sq]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, sum_eq_single_of_mem x hx]
  · rw [← mul_sum, AddChar.sum_apply_eq_ite, ite_eq_left (sub_self _), Complex.ofReal_pow]
    ring
  · intro y _ h
    rw [← mul_sum, AddChar.sum_apply_eq_ite, ite_eq_right (sub_ne_zero.mpr h.symm), mul_zero]

theorem second_moment (X : Finset G) :
    (∑ ψ : AddChar G ℂ, ‖∑ x ∈ X, ψ x‖^2) = (Fintype.card G : ℝ) * X.card := by
  simpa using parseval_weighted X (fun _ => 1)

variable [DecidableEq G]

def overlap (X : Finset G) (g : G) : ℕ := (X ∩ shift X g).card

/-- The multiplicities of the differences can be used with arbitrary weights. -/
theorem count_differences {R : Type*} [Semiring R] (X : Finset G) (w : G → R) :
    (∑ g : G, overlap X g * w g) = ∑ x ∈ X, ∑ y ∈ X, w (x-y) := by
  have one (g : G) : (overlap X g : R) * w g =
      ∑ x ∈ X, if x-g ∈ X then w g else 0 := by
    have h : X ∩ shift X g = X.filter fun x => x-g ∈ X := by
      ext x
      simp [mem_shift]
    rw [overlap, h, ← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [one]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Equiv.subLeft x).sum_comp (fun g => if x-g ∈ X then w g else 0)]
  simp

theorem total_overlap_eq (X : Finset G) :
    ∑ g : G, (overlap X g : ℝ) = (X.card : ℝ)^2 := by
  simpa [sq] using count_differences X (fun _ => (1 : ℝ))

theorem overlap_transform (X : Finset G) (ψ : AddChar G ℂ) :
    ∑ g : G, (overlap X g : ℂ) * ψ g = ((‖∑ x ∈ X, ψ x‖^2 : ℝ) : ℂ) := by
  rw [count_differences]
  simpa using (expand_sq X (fun _ => 1) ψ).symm

theorem fourth_moment (X : Finset G) :
    (∑ ψ : AddChar G ℂ, (‖∑ x ∈ X, ψ x‖^2)^2) =
        Fintype.card G * ∑ g : G, (overlap X g : ℝ)^2 := by
  have h := parseval_weighted univ (fun g => (overlap X g : ℝ))
  simpa only [Complex.ofReal_natCast, overlap_transform, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] using h

/-- The identity character is separated before using a pointwise majorant. -/
theorem energy_limit (X : Finset G) {a : ℝ}
    (cap : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ x ∈ X, ψ x‖^2 ≤ (X.card : ℝ)^2 * a^2) :
    (Fintype.card G : ℝ) * (∑ g : G, (overlap X g : ℝ)^2) ≤
      (X.card : ℝ)^4 + (X.card : ℝ)^2 * a^2 *
        ((Fintype.card G : ℝ) * X.card - (X.card : ℝ)^2) := by
  classical
  let Y := (univ : Finset (AddChar G ℂ)).erase 0
  have d : (∑ ψ ∈ Y, ‖∑ x ∈ X, ψ x‖^2) + (X.card : ℝ)^2 = (Fintype.card G : ℝ) * X.card := by
    rw [← second_moment X, ← sum_erase_add _ _ (mem_univ (0 : AddChar G ℂ))]
    simp [Y]
  have e : (∑ ψ ∈ Y, (‖∑ x ∈ X, ψ x‖^2)^2) + (X.card : ℝ)^4 =
      (Fintype.card G : ℝ) * (∑ g : G, (overlap X g : ℝ)^2) := by
    rw [← fourth_moment X, ← sum_erase_add _ _ (mem_univ (0 : AddChar G ℂ))]
    simp [Y, ← pow_mul]
  have h := sum_le_sum (s := Y) (fun ψ hψ =>
    mul_le_mul_of_nonneg_right (cap ψ (mem_erase.mp hψ).1) (sq_nonneg ‖∑ x ∈ X, ψ x‖))
  rw [← mul_sum] at h
  simp_rw [← sq] at h
  rw [← e, ← d, add_sub_cancel_right, add_comm]
  gcongr

#print axioms expand_sq
#print axioms parseval_weighted
#print axioms second_moment
#print axioms count_differences
#print axioms total_overlap_eq
#print axioms overlap_transform
#print axioms fourth_moment
#print axioms energy_limit


/-- Rescale from integer multiplicities to a function of mean u. -/
theorem normalized_variance {ι : Type*} (s : Finset ι) (H : ι → ℝ)
    {b u a : ℝ} (hn : 0 < (s.card : ℝ)) (hb : 0 < b) (hmean : (s.card : ℝ)*u=b)
    (mass : (∑ g ∈ s, H g) = b^2)
    (energy : (s.card : ℝ)*(∑ g ∈ s, (H g)^2) ≤
        b^4 + b^2*a^2*((s.card : ℝ)*b-b^2)) :
    (∑ g ∈ s, (H g/b-u)^2) ≤ (s.card : ℝ)*u*(1-u)*a^2 := by
  have mean : ∑ i ∈ s, H i/b = b := by
    rw [← sum_div, mass, sq, mul_div_cancel_right₀ _ hb.ne']
  have point (g : ι) : (H g/b-u)^2 = (H g)^2/b^2 - 2*u*(H g/b) + u^2 := by
    rw [← div_pow]
    ring
  simp_rw [point]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, mean, sum_const, nsmul_eq_mul,
    show (s.card : ℝ) * u^2 = b*u by rw [sq, ← mul_assoc, hmean], hmean]
  apply le_of_mul_le_mul_left _ (mul_pos hn (sq_pos_of_pos hb))
  rw [mul_assoc, mul_add, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hb.ne')]
  linear_combination energy + (b^3 * a^2 - b^3) * hmean

/-- The discrete second-moment certificate. Here y is an upper bound
    on the density and y*t is the level where the positive part starts. -/
theorem discrete_second (X : Finset G) (z : G → ℝ) (hx : X.Nonempty)
    {a y t : ℝ} (hy : y < 1) (ht : 0 ≤ t)
    (density : (X.card : ℝ)/Fintype.card G ≤ y)
    (lower : ∀ g, z g ≤ (overlap X g : ℝ) / X.card)
    (cap : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ x ∈ X, ψ x‖^2 ≤ (X.card : ℝ)^2 * a^2) :
    (∑ g, (max (z g-y*t) 0)^2) ≤ (X.card : ℝ) * ((1-y)*a^2 + y*(1-t)^2) := by
  let s : Finset G := univ
  let u := (X.card : ℝ)/Fintype.card G
  have hn : 0 < (s.card : ℝ) := by simp only [s,card_univ]; positivity
  have hb : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
  have hu : 0 ≤ u := by unfold u; positivity
  have hmean : (s.card : ℝ)*u = X.card := by
    simp only [s, card_univ, u]
    exact mul_div_cancel₀ _ (by positivity)
  have mean : (∑ g ∈ s, (overlap X g : ℝ) / X.card) = (s.card : ℝ)*u := by
    rw [hmean, ← sum_div, total_overlap_eq, sq, mul_div_cancel_right₀ _ hb.ne']
  have var := normalized_variance s (fun g => (overlap X g : ℝ)) hn hb hmean
    (total_overlap_eq X) (energy_limit X cap)
  have bounded (g : G) (_ : g ∈ s) : 0 ≤ (overlap X g : ℝ)/X.card ∧
      (overlap X g : ℝ)/X.card ≤ 1 := by
    refine ⟨by positivity, (div_le_one hb).mpr ?_⟩
    have h : overlap X g ≤ X.card := card_le_card inter_subset_left
    exact_mod_cast h
  have h := uniform_variance s z _ hu density hy ht bounded (fun g _ => lower g) mean var
  rw [hmean] at h
  exact h

#print axioms normalized_variance
#print axioms discrete_second

end Arxiv.«2612.03591».Moment
