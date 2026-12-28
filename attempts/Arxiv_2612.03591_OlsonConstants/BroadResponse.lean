/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import UniformAxis
public import RateChain

/-!
# Forcing a progression from a checked family of slopes
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Growth Moment

open scoped Pointwise
open Threshold Rates

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {X R : ℕ} {params : Rates.Parameters}

def Stretch (R : ℕ) (C : Finset G) : Prop :=
  ∃ (q : ℕ) (p : G →+ ZMod q) (L : ℕ),
    0 < q ∧ Function.Surjective p ∧ 1 ≤ L ∧ 20000*L*Nat.card p.ker < R*C.card ∧
    ∀ i ∈ C, |signedPhase p i| ≤ (L : ℤ)

theorem broad_response (rate : 0 < params.L) (good : goodSlope X params.L params.K = true)
    (hc : 0 < C.card) (nonempty : Z.Nonempty)
    (generates : AddSubgroup.closure (C : Set G) = ⊤)
    (wide : X*C.card ≤ 10000*(directions C).card)
    (bad : ¬ Stretch params.L C) :
    Response params (directions C) Z C.card := by
  intro ε a t he ha limit moves peak first allow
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
  have big : params.L*C.card ≤ 20000*L*Nat.card M.p.ker := by
    by_contra! lt
    exact bad ⟨M.q,M.p,L,M.pos,M.onto,positive,lt,fun i hi => by
      rw [← axes_signed M short _ (sub hi)]
      exact bound _ (sub hi)⟩
  intro j hj
  have hfit : 2*j*L < M.q := by simpa [top] using fit g hg j hj
  have hb := uniform_axes rate good M (zero_direction C) symmetric_directions zero sign
    hc wide positive bound hg top big j hfit
  have hr : 10000*(j : ℝ)*((params.L : ℝ)*C.card) ≤
      100000000*((j • D).card : ℝ)+(params.L : ℝ)*(params.K*C.card) := by exact_mod_cast hb
  change _ ≤ ((j • D).card : ℝ)
  unfold deci
  linarith only [hr]

#print axioms broad_response

end Arxiv.«2612.03591».Lift
