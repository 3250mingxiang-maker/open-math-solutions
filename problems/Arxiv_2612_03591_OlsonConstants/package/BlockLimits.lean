/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ParallelCount
public import PackedState

/-!
# Upper bounds on the bit count in every surviving state
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}

def used (n m x : ℕ) :=
  counts m (readAt m 0 n x) + readAt m 256 7 x + stripe m * (250-n)

def capacity (k m x : ℕ) := readAt m 256 7 x + stripe m * (255-3*k)

def seen (m x : ℕ) := readAt m 128 128 x + stripe m * lowOnes 128

theorem room_at (x k : ℕ) (step : j < m) :
    frame j (capacity k m x) = field 256 7 (frame j x) + (255-3*k) := by
  rw [capacity,masked_add _ _ _ _ _ (by decide) (by omega),read_frame _ (by decide) step,
    frame_same step (by omega)]

theorem used_at (x : ℕ) (cap : n ≤ 128) (step : j < m) :
    frame j (used n m x) =
      countBits (field 0 n (frame j x)) 128 + field 256 7 (frame j x) + (250-n) := by
  have aux (i : ℕ) :
      frame i (counts m (readAt m 0 n x) + readAt m 256 7 x) =
      frame i (counts m (readAt m 0 n x)) + frame i (readAt m 256 7 x) := by
    apply frame_sum
    intro v
    have := counts_lt m v (readAt m 0 n x)
    have := read_lt m v 256 7 x (by decide)
    omega
  rw [used,frame_sum]
  · rw [aux,frame_counts _ step,read_frame _ (by omega) step,read_frame _ (by decide) step,
      frame_same step (by omega)]
  intro i
  rw [aux]
  have := counts_lt m i (readAt m 0 n x)
  have := read_lt m i 256 7 x (by decide)
  have := frame_repeat_lt i m (r := 8) (a := 250-n) (by decide) (by omega)
  omega

theorem seen_at (x : ℕ) (step : j < m) :
    frame j (seen m x) = field 128 128 (frame j x) + lowOnes 128 := by
  rw [seen,masked_add _ _ _ _ _ (by decide) (by decide),read_frame _ (by decide) step,
    frame_same step (by decide)]

theorem linear_allowance : ∀ r : Fin 43, 3*r.val ≤ Tariffs.proposed r.val+4 := by
  decide +kernel

theorem support_limit [Fintype G] (size : f.prod = Fintype.card G)
    (small : t ≤ 42) (free : IsZeroSumFree A) (sub : P ⊆ A)
    (need : (A \ P).card = t) (rep : Represents h P t z) :
    countBits (field 0 f.prod z) 128 + 3*t ≤ f.prod+5 := by
  have l := linear_allowance ⟨t,by omega⟩
  change 3*t ≤ Tariffs.proposed t+4 at l
  have lower := Tariffs.proposed_prior G (A \ P) (by omega)
    (fun _ hx => free _ (hx.trans sdiff_subset))
  have count := capacity128 h size rep
  rw [rep_support h sub] at count
  have limit := prefix_card free sub
  have := card_le_univ (Support.sums A id)
  rw [need] at lower
  omega

#print axioms room_at
#print axioms used_at
#print axioms seen_at
#print axioms linear_allowance
#print axioms support_limit

end Arxiv.«2612.03591».Exhaust.Batch
