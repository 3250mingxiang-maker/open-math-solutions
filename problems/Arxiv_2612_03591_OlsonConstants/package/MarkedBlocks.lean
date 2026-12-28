/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ReadFrame

/-!
# Selectors and occupancy flags for moving entire blocks
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def Marked (m x : ℕ) : Prop :=
  ∀ i, frame i x ≠ 0 → i < m ∧ (frame i x).testBit 287 = true

def Tracks (x y : ℕ) : Prop :=
  ∀ i, frame i x ≠ 0 → ∃ j, frame j y = frame i x

def splitOff (m r x : ℕ) := x &&& flags ((x >>> r) &&& stripe m)

variable {m n x y a b e i j k r : ℕ}

theorem tracks_trans (f : Tracks x y) (g : Tracks y a) : Tracks x a := by
  intro i nz
  obtain ⟨j,hj⟩ := f i nz
  obtain ⟨k,hk⟩ := g j (hj.symm ▸ nz : frame j y ≠ 0)
  exact ⟨k,hk.trans hj⟩

theorem frame_select (sel : Selector m a) (j x : ℕ) :
    frame j (x &&& flags a) = if frame j a = 1 then frame j x else 0 := by
  rw [frame_and,flagged sel]
  split
  · exact ones_self (frame_lt _ _)
  exact Nat.and_zero _

theorem block_split (m r x j : ℕ) :
    frame j (splitOff m r x) = frame j x ∧ frame j (x ^^^ splitOff m r x) = 0 ∨
    frame j (splitOff m r x) = 0 ∧ frame j (x ^^^ splitOff m r x) = frame j x := by
  rw [frame_xor,splitOff,frame_select (masked m _)]
  split <;> simp

theorem mark_split (ok : Marked m x) (r : ℕ) :
    Marked m (splitOff m r x) ∧ Marked m (x ^^^ splitOff m r x) := by
  constructor
  · intro i nz
    have eq := ((block_split m r x i).resolve_right fun h => nz h.1).1
    rw [eq] at nz ⊢
    exact ok i nz
  intro i nz
  have eq := ((block_split m r x i).resolve_left fun h => nz h.2).2
  rw [eq] at nz ⊢
  exact ok i nz

theorem mark_down (ok : Marked m x) (d : ℕ) : Marked m (x >>> (288*d)) := by
  intro i nz
  rw [frame_down] at nz ⊢
  obtain ⟨lt,bit⟩ := ok _ nz
  exact ⟨by omega,bit⟩

theorem track_shift (eq : (y <<< (288*k)) = x) : Tracks x y := by
  subst x
  intro i nz
  by_cases lt : i < k
  · exact (nz (frame_before lt _)).elim
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  exact ⟨j,(frame_up j k y).symm⟩

#print axioms tracks_trans
#print axioms frame_select
#print axioms block_split
#print axioms mark_split
#print axioms mark_down
#print axioms track_shift

end Arxiv.«2612.03591».Exhaust.Batch
