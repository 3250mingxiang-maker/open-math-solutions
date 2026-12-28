/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FirstLeg
public import StopPoint

/-!
# The support reserve forces a stopping set above size 200
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A C : Finset G} {c d w v : ℕ}

theorem remain_generated (hc : 201 ≤ c) (hu : 80*w+80*11500 ≤ 47*c*(c+1)) :
    5*w < 3*(c-1)*(c-1) := by
  have h := Nat.sub_add_cancel (show 1 ≤ c by omega)
  nlinarith [Nat.mul_le_mul_right c hc]

theorem save_cost (hc : 201 ≤ c) (hu : 80*w+80*11500 ≤ 47*c*(c+1))
    (h : d+v = w) (step : 47*c < 40*d) :
    80*v+80*11500 ≤ 47*(c-1)*(c-1+1) := by
  have := Nat.sub_add_cancel (show 1 ≤ c by omega)
  nlinarith

theorem march_to_quiet (ha : IsZeroSumFree A) (march : March A C) :
    ∃ B, March A B ∧ Quiet B := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨way,gen,lo,space,cost⟩ := march
    have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.1)
    have big : 201 ≤ C.card := by
      by_contra! le
      have lower := at_200 hf lo
      rw [show C.card = 200 by omega] at cost
      omega
    obtain ⟨x,hx,d,h,move⟩ := minimal_erasure hf (by omega)
    by_cases small : 40*d ≤ 47*C.card
    · exact ⟨C,⟨way,gen,lo,space,cost⟩,fun g hg => by have := move g hg; omega⟩
    have keep := retain hf gen hx big (remain_generated big cost)
    have he := card_erase_of_mem hx
    have up : 5*(sums C id).card ≤ 3*C.card*(C.card+1) := by nlinarith
    apply ih _ (erase_ssubset hx)
    exact ⟨route_erase hx way up,keep,by omega,by omega,by
      rw [he]
      exact save_cost big cost h (by omega)⟩

#print axioms remain_generated
#print axioms save_cost
#print axioms march_to_quiet

end Arxiv.«2612.03591».Threshold
