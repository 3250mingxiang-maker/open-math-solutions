/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MarkedBlocks

/-!
# A checked disjoint union of two arrays of occupied blocks
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

variable {m n x y a b e i j k r : ℕ}

theorem no_collision (a : Marked m x) (b : Marked m y)
    (test : ((x &&& y) &&& (stripe m * 2^287)) = 0) (i : ℕ) :
    frame i x = 0 ∨ frame i y = 0 := by
  by_contra! nz
  obtain ⟨lt,hx⟩ := a _ nz.1
  have hy := (b _ nz.2).2
  have wrong := congrArg (fun v => (frame i v).testBit 287) test
  rw [frame_and,frame_and,frame_same lt (by decide),Nat.testBit_and,Nat.testBit_and,
    hx,hy,frame_zero] at wrong
  contradiction

theorem merge_mark (a : Marked m x) (b : Marked m y)
    (clear : ∀ i, frame i x = 0 ∨ frame i y = 0) :
    Marked m (x ||| y) := by
  intro i nz
  rw [frame_or] at nz ⊢
  rcases clear i with hx|hy
  · rw [hx,Nat.zero_or] at nz ⊢
    exact b _ nz
  rw [hy,Nat.or_zero] at nz ⊢
  exact a _ nz

theorem merge_track (clear : ∀ i, frame i x = 0 ∨ frame i y = 0) :
    Tracks x (x ||| y) ∧ Tracks y (x ||| y) := by
  constructor
  · intro i nz
    refine ⟨i,?_⟩
    rw [frame_or,(clear i).resolve_left nz,Nat.or_zero]
  intro i nz
  refine ⟨i,?_⟩
  rw [frame_or,(clear i).resolve_right nz,Nat.zero_or]

theorem moves_track (small : Tracks (splitOff m r x) y)
    (rest : Tracks (x ^^^ splitOff m r x) y) : Tracks x y := by
  intro i nz
  rcases block_split m r x i with l|h
  · rw [← l.1] at nz ⊢
    exact small _ nz
  rw [← h.2] at nz ⊢
  exact rest _ nz

#print axioms no_collision
#print axioms merge_mark
#print axioms merge_track
#print axioms moves_track

end Arxiv.«2612.03591».Exhaust.Batch
