/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BlockLimits

/-!
# Retaining every block from a hypothetical free completion
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def keep (n k m x : ℕ) : ℕ :=
  let bad := (capacity k m x ||| used n m x) >>> 8
  ((seen m x >>> 128) &&& (stripe m ^^^ bad)) &&& stripe m

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}

theorem sees_unique (step : j < m) (nonzero : field 128 128 (frame j x) ≠ 0) :
    (seen m x).testBit (288*j+128) = true := by
  rw [← bit_in j _ (by decide),seen_at _ step,Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]
  have := field_lt 128 128 (frame j x)
  change (field 128 128 (frame j x) + (2^128-1))/2^128 % 2 = 1
  omega

theorem keep_state [Fintype G] (size : f.prod = Fintype.card G)
    (cap : f.prod ≤ 128) (step : j < m) (small : t ≤ 42)
    (left : t ≤ k) (high : k ≤ 85) (free : IsZeroSumFree A) (sub : P ⊆ A)
    (need : (A \ P).card = t) (rep : Represents h P t (frame j x)) :
    frame j (keep f.prod k m x) = 1 := by
  have hit := sees_unique step (unique_ne h cap sub free rep)
  have lim := support_limit h size small free sub need rep
  have off : (capacity k m x ||| used f.prod m x).testBit (288*j+8) = false := by
    rw [← bit_in j _ (by decide),frame_or,Nat.testBit_or,room_at _ _ step,
      used_at _ cap step,rep.left,Nat.testBit_lt_two_pow (by omega),
      Nat.testBit_lt_two_pow (by omega)]
    rfl
  have bit : (frame j (keep f.prod k m x)).testBit 0 = true := by
    have mark : (stripe m).testBit (288*j+0) = true := by
      rw [← bit_in j _ (by decide),frame_stripe,ite_eq_left step]; rfl
    rw [bit_in j _ (by decide),keep]
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight]
    rw [show 128+(288*j+0) = 288*j+128 by omega,hit,mark,
        show 8+(288*j+0) = 288*j+8 by omega,off]
    rfl
  have low : frame j (keep f.prod k m x) ≤ frame j (stripe m) := masked m _ j
  rw [frame_stripe,ite_eq_left step] at low
  by_contra! bad
  rw [show frame j (keep f.prod k m x) = 0 by omega] at bit
  contradiction

#print axioms sees_unique
#print axioms keep_state

end Arxiv.«2612.03591».Exhaust.Batch
