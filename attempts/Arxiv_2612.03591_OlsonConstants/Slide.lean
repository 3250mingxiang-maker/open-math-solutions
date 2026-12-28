/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import JoinBlocks

/-!
# Shifting active blocks to fill empty positions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def bump (m j x : ℕ) : ℕ :=
  let hop := splitOff m (264+j) x
  let gap := 288*2^j
  let drop := hop >>> gap
  let rest := x ^^^ hop
  if ((rest &&& drop) &&& (stripe m * 2^287)) = 0 ∧ (drop <<< gap) = hop
    then rest ||| drop
    else 0

def slide (m x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => bump m j (slide m x j)

variable {m n x y a b e i j k r : ℕ}

theorem bump_progress (marked : Marked m x) (nz : bump m j x ≠ 0) :
    Marked m (bump m j x) ∧ Tracks x (bump m j x) := by
  unfold bump at nz ⊢
  dsimp only at nz ⊢
  split
  case isFalse h => exact (nz (ite_eq_right h)).elim
  rename_i test
  obtain ⟨move,stay⟩ := mark_split marked (264+j)
  have dest := mark_down move (2^j)
  have dis := no_collision stay dest test.1
  obtain ⟨save,put⟩ := merge_track dis
  exact ⟨merge_mark stay dest dis,moves_track (tracks_trans (track_shift test.2) put) save⟩

theorem bump_null (m j : ℕ) : bump m j 0 = 0 := by simp [bump,splitOff]

theorem slide_ok (marked : Marked m x) (nz : slide m x k ≠ 0) :
    Marked m (slide m x k) ∧ Tracks x (slide m x k) := by
  induction k with
  | zero => exact ⟨marked,fun i _ => ⟨i,rfl⟩⟩
  | succ k ih =>
    rw [slide] at nz ⊢
    have before : slide m x k ≠ 0 := by
      intro h
      exact nz (by rw [h,bump_null])
    obtain ⟨prev,link⟩ := ih before
    obtain ⟨next,step⟩ := bump_progress prev nz
    exact ⟨next,tracks_trans link step⟩

#print axioms bump_progress
#print axioms bump_null
#print axioms slide_ok

end Arxiv.«2612.03591».Exhaust.Batch
