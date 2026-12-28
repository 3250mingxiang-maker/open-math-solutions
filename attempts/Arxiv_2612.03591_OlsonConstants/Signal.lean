/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LiftWords
public import Layers

/-!
# From a finite Fourier test to short words

On satisfying a strict comparison of two rational expressions, one
can use all word counts in the normalized lift through a chosen radius.
The hypotheses give the moment and sine thresholds explicitly.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Moment Support Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {D X : Finset G}

omit [AddCommGroup G] [DecidableEq G] in
theorem relative_short {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (e : G → ℤ) (x : G)
    (h : |relative e q x| < 1/(2*(k : ℝ))) :
    2*k*(e x).natAbs < q := by
  have hq' : 0 < (q : ℝ) := by positivity
  rw [relative,abs_div,abs_of_pos hq',div_lt_div_iff₀ hq' (by positivity),
      one_mul,mul_comm] at h
  have hi : 2*(k : ℤ)*|e x| < (q : ℤ) := by exact_mod_cast h
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

theorem uniform_radius {k : ℕ} (hk : 0 < k) (hd : D.Nonempty)
    {e : G → ℤ} (M : Model (D : Set G) e)
    (h : ∀ x ∈ D, |relative e M.q x| < 1/(2*(k : ℝ))) :
    ∃ L : ℕ, (∀ x ∈ D, |e x| ≤ (L : ℤ)) ∧ 2*k*L < M.q ∧
      ∀ r : ℕ, r ≤ k → (r • axes D e).card = (r • D).card := by
  obtain ⟨x,hx,top⟩ := exists_max_image D (fun x => (e x).natAbs) hd
  have bound (y : G) (hy : y ∈ D) : |e y| ≤ ((e x).natAbs : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast top y hy
  have short := relative_short hk M.pos e x (h x hx)
  refine ⟨_,bound,short,fun r hr => lift_word_count M bound ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr)) short

variable [Fintype G]

theorem phase_cut (ψ : AddChar G ℂ) (hne : ψ ≠ 0) (gen : AddSubgroup.closure (D : Set G) = ⊤)
    {δ s : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ seventh (3.141592*s))
    (move : ∀ x ∈ D, (boundary X x : ℝ) ≤ δ)
    (test : δ^2 < ‖∑ x ∈ X, ψ x‖^2 * seventh (3.141592*s)^2) :
    ∃ (e : G → ℤ) (M : Model (D : Set G) e), ∀ x ∈ D, |relative e M.q x| < s := by
  obtain ⟨e,M,v,h,rangev,phase⟩ := normalized_character ψ hne D gen
  refine ⟨e,M,fun x hx => (h _ hx).trans_lt
    (discrete_phase hs (rangev x) hp (sq_nonneg _) test ?_)⟩
  have hb := (sine_bound X ψ x (phase x)).trans (move x hx)
  rw [mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb 2

theorem layer_coefficient (X : Finset G) (hx : X.Nonempty)
    (c : ℕ → ℝ) (k : ℕ) {δ a y t : ℝ} (hd : 0 ≤ δ)
    (size : ∀ j ≤ k, cumulative c j ≤ (j • D).card)
    (step : ∀ g ∈ D, (boundary X g : ℝ) ≤ δ)
    (hy : y < 1) (ht : 0 ≤ t)
    (density : (X.card : ℝ)/Fintype.card G ≤ y)
    (test : (X.card : ℝ) * ((1-y)*a^2 + y*(1-t)^2) <
      ∑ j ∈ range (k+1), c j * (max (1-j*(δ/X.card)-y*t) 0)^2) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ (X.card : ℝ)^2 * a^2 < ‖∑ x ∈ X, ψ x‖^2 := by
  by_contra! h
  have hb : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
  have loss (j : ℕ) (_ : j ≤ k) (g : G) (hg : g ∈ j • D) :
      (boundary X g : ℝ) ≤ j*(δ/X.card)*X.card := by
    rw [mul_assoc,div_mul_cancel₀ _ hb.ne']
    exact word_boundary X D step j _ hg
  exact test.not_ge
    (layered_bounds X hx (fun j => j • D) c k (by positivity) size loss hy ht density h).2

theorem layer_radius (X : Finset G) (hx : X.Nonempty) (hd : D.Nonempty)
    (gen : AddSubgroup.closure (D : Set G) = ⊤)
    (c : ℕ → ℝ) (k : ℕ) {r : ℕ} (hr : 0 < r) {δ a y t : ℝ} (hn : 0 ≤ δ)
    (size : ∀ j ≤ k, cumulative c j ≤ (j • D).card)
    (step : ∀ g ∈ D, (boundary X g : ℝ) ≤ δ)
    (hy : y < 1) (ht : 0 ≤ t)
    (density : (X.card : ℝ)/Fintype.card G ≤ y)
    (moment : (X.card : ℝ) * ((1-y)*a^2 + y*(1-t)^2) <
      ∑ j ∈ range (k+1), c j * (max (1-j*(δ/X.card)-y*t) 0)^2)
    (pos : 0 ≤ seventh (3.141592*(1/(2*(r : ℝ)))))
    (test : δ^2 < (X.card : ℝ)^2 * a^2 * seventh (3.141592*(1/(2*(r : ℝ))))^2) :
    ∃ (e : G → ℤ) (M : Model (D : Set G) e) (L : ℕ),
      (∀ x ∈ D, |e x| ≤ (L : ℤ)) ∧ 2*r*L < M.q ∧
      ∀ j : ℕ, j ≤ r → (j • axes D e).card = (j • D).card := by
  obtain ⟨ψ,hψ,hh⟩ := layer_coefficient X hx c k hn size step hy ht density moment
  obtain ⟨e,M,h⟩ := phase_cut ψ hψ gen (by positivity) pos step
    (test.trans_le (mul_le_mul_of_nonneg_right hh.le (sq_nonneg _)))
  exact ⟨e,M,uniform_radius hr hd M h⟩

#print axioms relative_short
#print axioms uniform_radius
#print axioms phase_cut
#print axioms layer_coefficient
#print axioms layer_radius

end Arxiv.«2612.03591».Lift
