/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rescale
public import EarlyCharge

/-!
# Using the central interval without restoring deleted terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C Z : Finset G}
  {r q : ℕ} [NeZero q] {p : G →+ ZMod q} {f : G → G × ℤ} {B Ω : ℤ}

theorem oriented_lower (hf : IsZeroSumFree C) (onto : Function.Surjective p)
    (align : Oriented C p f) (cap : KernelBounds (Nat.card p.ker) (zeros C f))
    (fee : Fee (Nat.card p.ker) (zeros C f) C.card B ≤ Ω)
    (start : Covers p C f B (weight C f-B)) :
    (C.card : ℤ)^2-Ω ≤ 2*((sums C id).card : ℤ) := by
  obtain ⟨R,hr,eq⟩ := align.2.2.2
  obtain ⟨x,unique⟩ := unique_signs hf hr
  rw [← eq] at unique
  have inj : Set.InjOn (fun i => (f i).1) C := by rw [eq]; exact injective_signs hf R
  have low := Coverage.width align.1 (fun i hi => (align.2.1 i hi).1)
    inj rfl le_rfl le_rfl cap.1 fee
  have h := central_support onto start unique rfl low
  rwa [eq,signed_card hr] at h

theorem covered_lower (hc : 500 ≤ C.card) (ha : IsZeroSumFree C)
    (onto : Function.Surjective p) (align : Oriented C p f)
    {L : ℕ} (hl : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*C.card)
    (box : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    (C.card : ℤ)^2-(14*C.card+1024) ≤ 2*((sums C id).card : ℤ) := by
  have hi : 10*Nat.card p.ker < 13*C.card := by
    nlinarith [Nat.mul_le_mul_right (Nat.card p.ker) hl]
  have cap := headroom ha align
  have rect := make_rectangle (by omega) ha onto align hl short box cap
  by_cases long : 11 ≤ L
  · obtain ⟨size,start⟩ := tall_seed rect (.inl long)
    exact oriented_lower ha onto align cap (local_fee hc hi cap size) start
  by_cases several : 3 ≤ L
  · have fit : C.card ≤ L*Nat.card p.ker+zeros C f := by
      have := exterior_count rect.nn
      have := rect.count
      omega
    have fee := broad_fee hc several (by omega) fit short cap.2.1
    have seed := intermediate_cover rect several (by omega)
    have gain := gains_two several
    have le : 5*L-gains L 2 ≤ (6*L+1 : ℤ) := by split at gain <;> omega
    exact oriented_lower ha onto align cap fee (fun k hk hu => seed k (by omega) (by omega))
  have low : L ≤ 2 := by omega
  have hh := shallow_large rect low
  have size : EndpointSize (Nat.card p.ker) C.card (2*((turns C.card : ℕ) : ℤ)+2) := by
    refine ⟨by omega,by omega,?_⟩
    intro _
    unfold turns
    split <;> omega
  exact oriented_lower ha onto align cap (local_fee hc hi cap size) (shallow_cover rect low)

theorem local_lower (data : Window r C Z) :
    C.card*C.card ≤ 2*(sums C id).card+14*C.card+1024 := by
  have hc : 500 ≤ C.card := by have := data.lower; have := data.large; omega
  obtain ⟨q,p,L,hq,onto,hl,short,box⟩ := Lift.all_progressions G r C Z data
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient C p
  have h := covered_lower hc data.free onto align hl short
    (fun i hi => (hf i).trans_le (box i hi))
  rw [sq] at h
  have lo : (C.card : ℤ)*C.card ≤ 2*((sums C id).card : ℤ)+14*C.card+1024 := by omega
  exact_mod_cast lo

#print axioms oriented_lower
#print axioms covered_lower
#print axioms local_lower

end Arxiv.«2612.03591».Threshold
