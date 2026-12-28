/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Improve

/-!
# Growth from the size of the directions and a peak on the smaller side
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise
open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε a t r e y u z α d v : ℝ}

theorem early_expansion (hc : 0 < C.card) (nonempty : Z.Nonempty)
    (generates : AddSubgroup.closure (C : Set G) = ⊤)
    (wide : 19*C.card ≤ 10*(directions C).card) (bad : ¬ Progression C)
    (he : 0 < ε) (ha : 0 < a) (limit : ε ≤ 0.26*a)
    (moves : ∀ x ∈ directions C, (boundary Z x : ℝ) ≤ ε*Z.card)
    (peak : Peak Z a) (first : ε ≤ t) (allow : 2*t ≤ 3.1*a) :
    Expansion (directions C) C.card 2.6 0.425 ε t := by
  let D := directions C
  have sub : C ⊆ D := fun _ h => mem_directions.mpr (.inr (.inl h))
  have gen : AddSubgroup.closure (D : Set G) = ⊤ := by
    have h := AddSubgroup.closure_mono (show (C : Set G) ⊆ D from sub)
    rw [generates] at h
    exact top_unique h
  obtain ⟨e,M,fit⟩ := radius_from_peak gen nonempty he ha limit moves peak allow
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
    hc wide positive bound hg top big j hfit
  have hr : 26*(j : ℝ)*C.card ≤ 10*((j • D).card : ℝ)+11*C.card := by exact_mod_cast hb
  change _ ≤ ((j • D).card : ℝ)
  nlinarith [Nat.cast_nonneg (α := ℝ) C.card]

#print axioms early_expansion

end Arxiv.«2612.03591».Lift
