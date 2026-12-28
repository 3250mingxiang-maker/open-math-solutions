/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LargeOrder
public import RangeData

/-!
# A uniform margin at every size from 750 on
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Bounds

open Arxiv.«2612.03591».Bracket

theorem improved_start : Start 80000000 :=
  fun E _ _ _ B le hb => .inr (initial_range E B le hb)

theorem improved_cut : Above 7997999 :=
  order_cut (s := 4000) improved_start (by decide) (by decide) (by decide)

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem third_margin (hf : IsZeroSumFree C) (hc : 750 ≤ C.card) :
    C.card*C.card ≤ 3*(sums C id).card := by
  rcases buffered_support improved_start hf with h|h
  · omega
  nlinarith [Nat.mul_le_mul hc hc]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem base_check : check 80000000 750 785 = true := by
  decide +kernel

theorem base_margin (hf : IsZeroSumFree C) (hc : C.card = 750) :
    231194 ≤ (sums C id).card := by
  have h : Through 80000000 750 :=
    fun E _ _ _ B h => initial_range E B (by omega)
  exact at_left h base_check hf hc

#print axioms improved_start
#print axioms improved_cut
#print axioms third_margin
#print axioms base_check
#print axioms base_margin

end Arxiv.«2612.03591».Threshold
