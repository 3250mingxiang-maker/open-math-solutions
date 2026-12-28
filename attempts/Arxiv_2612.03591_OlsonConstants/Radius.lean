/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import AxisGrowth
public import Geometry
public import Shape

/-!
# Progression or expansion at any radius permitted by a Fourier coefficient
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z D : Finset G} {ε a t : ℝ}

def Progression (C : Finset G) : Prop :=
  ∃ (q : ℕ) (p : G →+ ZMod q) (L : ℕ),
    0 < q ∧ Function.Surjective p ∧ 1 ≤ L ∧ 10*L*Nat.card p.ker < 13*C.card ∧
    ∀ i ∈ C, |signedPhase p i| ≤ (L : ℤ)

def Expansion (D : Finset G) (c α cost ε t : ℝ) : Prop :=
  ∀ j : ℕ, (j : ℝ)*ε ≤ t → α*c*(j-cost) ≤ (↑(j • D).card : ℝ)

def Peak (Z : Finset G) (a : ℝ) : Prop :=
  ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ (Z.card : ℝ)^2 * a^2 < ‖∑ x ∈ Z, ψ x‖^2

theorem radius_from_peak (hd : AddSubgroup.closure (D : Set G) = ⊤)
    (hz : Z.Nonempty) (he : 0 < ε) (ha : 0 < a) (limit : ε ≤ 0.26*a)
    (moves : ∀ x ∈ D, (boundary Z x : ℝ) ≤ ε*Z.card)
    (peak : Peak Z a) (allow : 2*t ≤ 3.1*a) :
    ∃ (e : G → ℤ) (M : Model (D : Set G) e),
      ∀ x ∈ D, ∀ j : ℕ, (j : ℝ)*ε ≤ t → 2*j*(e x).natAbs < M.q := by
  obtain ⟨ψ,hψ,hh⟩ := peak
  obtain ⟨e,M,v,h,rangev,phase⟩ := normalized_character ψ hψ D hd
  have pos : 0 < (Z.card : ℝ) := by exact_mod_cast card_pos.mpr hz
  have big : a*Z.card ≤ ‖∑ x ∈ Z, ψ x‖ := by
    rw [← mul_pow,mul_comm] at hh
    nlinarith [norm_nonneg (∑ x ∈ Z, ψ x)]
  refine ⟨e,M,?_⟩
  intro x hx j hj
  by_cases jp : 0 < j
  case neg => simpa [show j = 0 by omega] using M.pos
  have hb := (sine_bound Z ψ x (phase x)).trans (moves x hx)
  have le : |Real.sin (Real.pi*v x)| * a ≤ ε := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left big (abs_nonneg _)).trans hb
  have bound := small_phase (rangev x) ha he limit le
  have lh := mul_le_mul_of_nonneg_right (show 2*((j : ℝ)*ε) ≤ 3.1*a by linarith)
    (abs_nonneg (v x))
  refine relative_short jp M.pos e x ((h x hx).trans_lt ?_)
  rw [lt_div_iff₀ (by positivity)]
  by_contra! fail
  nlinarith [mul_le_mul_of_nonneg_right fail he.le]

theorem expansion_from_peak (data : Threshold.Shape C Z) (bad : ¬ Progression C)
    (he : 0 < ε) (ha : 0 < a) (limit : ε ≤ 0.26*a)
    (moves : ∀ x ∈ directions C, (boundary Z x : ℝ) ≤ ε*Z.card)
    (peak : Peak Z a) (first : ε ≤ t) (allow : 2*t ≤ 3.1*a) :
    Expansion (directions C) C.card 2.6 0.45 ε t := by
  let D := directions C
  have sub : C ⊆ D := fun _ h => mem_directions.mpr (.inr (.inl h))
  have gen : AddSubgroup.closure (D : Set G) = ⊤ := by
    have h := AddSubgroup.closure_mono (show (C : Set G) ⊆ D from sub)
    rw [data.gen] at h
    exact top_unique h
  obtain ⟨e,M,fit⟩ := radius_from_peak gen data.nonempty he ha limit moves peak allow
  have short (x : G) (hx : x ∈ D) : 2 * |e x| < M.q := by
    have := fit x hx 1 (by simpa using first)
    rw [← Int.natCast_natAbs]
    omega
  obtain ⟨zero,sign⟩ := axes_signs M (zero_direction C) symmetric_directions short
  obtain ⟨L,positive,bound,g,hg,top⟩ := high_axis M symmetric_directions sign
  have big : 13*C.card ≤ 10*L*Nat.card M.p.ker := by
    by_contra! lt
    exact bad ⟨M.q,M.p,L,M.pos,M.onto,positive,lt,fun i hi => by
      rw [← axes_signed M short _ (sub hi)]
      exact bound _ (sub hi)⟩
  intro j hj
  have hfit : 2*j*L < M.q := by simpa [top] using fit g hg j hj
  have hb := axes_growth M (zero_direction C) symmetric_directions zero sign
    data.positive data.wide positive bound hg top big j hfit
  have hr : 26*(j : ℝ)*C.card ≤ 10*((j • D).card : ℝ)+11*C.card := by exact_mod_cast hb
  change _ ≤ ((j • D).card : ℝ)
  nlinarith [Nat.cast_nonneg (α := ℝ) C.card]

#print axioms radius_from_peak
#print axioms expansion_from_peak

end Arxiv.«2612.03591».Lift
