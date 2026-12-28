/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import VariableRate

/-!
# Improving the radius with a variable expansion rate
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise
open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε a t r e y u z α d v : ℝ}

theorem tighter_expansion (data : Threshold.Shape C Z) (bad : ¬ Progression C)
    (he : 0 < ε) (ha : 0 < a) (limit : ε ≤ 0.26*a)
    (moves : ∀ x ∈ directions C, (boundary Z x : ℝ) ≤ ε*Z.card)
    (peak : Peak Z a) (first : ε ≤ t) (allow : 2*t ≤ 3.1*a) :
    Expansion (directions C) C.card 2.6 0.425 ε t := by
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

theorem initial_expansion (data : Shape C Z)
    (param : RateTest (directions C) Z C.card ε e y r)
    (slow : 0.7 ≤ r) (bound : t ≤ 1) :
    Expansion (directions C) C.card 1.4 0 ε t := by
  intro j hj
  let D := directions C
  have le : 7*(C.card : ℝ)*j ≤ 5*Fintype.card G := by
    have h := mul_le_mul_of_nonneg_right (hj.trans bound) (Nat.cast_nonneg (α := ℝ) Z.card)
    rw [mul_assoc,param.rate] at h
    have side : 2*(Z.card : ℝ) ≤ Fintype.card G := by exact_mod_cast data.side
    have h₁ := mul_le_mul_of_nonneg_right slow
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) C.card) (Nat.cast_nonneg (α := ℝ) j))
    linarith only [h,h₁,side]
  cases j with
  | zero => simp
  | succ j =>
    have estimate : min (5*(Fintype.card G : ℝ)) (7*(C.card : ℝ)*(j+1 : ℕ)) ≤
        5*(((j+1) • D).card : ℝ) := by exact_mod_cast data.balls j
    rw [min_eq_right le] at estimate
    change _ ≤ (((j+1) • D).card : ℝ)
    linarith


theorem improve_expansion (data : Shape C Z) (bad : ¬ Progression C)
    (p : RateTest (directions C) Z C.card ε e y r)
    (grow : Expansion (directions C) C.card α d ε t)
    (speed : 0 ≤ α) (cost : 0 ≤ d) (ht : 0 ≤ t)
    (le : t ≤ z) (scale : z = 1-y*u) (hu : 0 ≤ u)
    (pass : r*((1-y)*a^2+y*(1-u)^2) < α*((z^3-(z-t)^3)/3-e*((1/2+d)*z^2+(z-t)^2/2)))
    (ha : 0 < a) (limit : e ≤ 0.26*a) (start : e ≤ v) (endpt : 2*v ≤ 3.1*a) :
    Expansion (directions C) C.card 2.6 0.425 ε v :=
  tighter_expansion data bad p.positive ha (p.limit.trans limit) p.moves
    (sharpened_peak p grow speed cost ht le scale hu pass) (p.limit.trans start) endpt

#print axioms tighter_expansion
#print axioms initial_expansion
#print axioms improve_expansion

end Arxiv.«2612.03591».Lift
