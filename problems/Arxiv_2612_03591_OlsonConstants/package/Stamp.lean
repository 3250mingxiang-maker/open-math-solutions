/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MarkedBlocks
public import KeepSlot

/-!
# Adding auxiliary positions to an array without changing a live state
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def stamp (m y : ℕ) :=
  (stripe m * 2^287) ||| (readAt m 0 23 y <<< 264)

def mark (m a x y : ℕ) := (x ||| stamp m y) &&& flags a

variable {m n x y a b e i j k r : ℕ}

theorem stamp_frame (y : ℕ) (step : j < m) :
    frame j (stamp m y) = 2^287 ||| (field 0 23 (frame j y) <<< 264) := by
  rw [stamp,frame_or,frame_same step (by decide),frame_shl,read_frame _ (by decide) step]
  intro i
  have := read_lt m i 0 23 y (by decide)
  omega

theorem mark_marked (x y : ℕ) (sel : Selector m a) : Marked m (mark m a x y) := by
  intro i nz
  rw [mark,frame_select sel] at nz ⊢
  split at nz
  case isFalse => contradiction
  rename_i eq
  have lt : i < m := by
    have := sel i
    rw [eq,frame_stripe] at this
    split at this <;> omega
  refine ⟨lt,?_⟩
  rw [ite_eq_left eq,frame_or,stamp_frame _ lt,Nat.testBit_or,Nat.testBit_or]
  rw [show (2^287 : ℕ).testBit 287 = true by decide,Bool.true_or,Bool.or_true]

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {z t : ℕ}

theorem mark_state (cap : f.prod ≤ 128) (step : j < m)
    (sel : Selector m a) (onBit : frame j a = 1)
    (rep : Represents h P t (frame j x)) (y : ℕ) :
    Represents h P t (frame j (mark m a x y)) := by
  apply via_bits h cap rep
  intro i lt
  rw [mark,frame_select sel,ite_eq_left onBit,frame_or,stamp_frame _ step,Nat.testBit_or,
    Nat.testBit_or,Nat.testBit_shiftLeft]
  have empty : (2^287 : ℕ).testBit i = false := by
    rw [← Nat.one_shiftLeft,Nat.testBit_shiftLeft]
    simp [show ¬287 ≤ i by omega]
  rw [empty]
  simp [show ¬264 ≤ i by omega]

theorem within_new (fit : (x >>> (288*m)) = 0) (nz : frame i x ≠ 0) : i < m := by
  by_contra! large
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  exact nz (by rw [← frame_down,fit,frame_zero])

#print axioms stamp_frame
#print axioms mark_marked
#print axioms mark_state
#print axioms within_new

end Arxiv.«2612.03591».Exhaust.Batch
