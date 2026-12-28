/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import VectorSearch
public import EncodeState

/-!
# Using simultaneous search when all fields fit
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 240000

def route (adj : ℕ → ℕ → Bool) (n k : ℕ) (rs : List Row) (a u : ℕ) : Bool :=
  if n ≤ 128 ∧ k ≤ 42 ∧ rs.length ≤ 86 ∧ k+3 ≤ rs.length then
    vectorSearch n rs 1 (encodeState k a u)
  else visit adj n k rs a u

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}
  {adj : ℕ → ℕ → Bool}

theorem route_complete [Fintype G] (ok : valid f rows = true)
    (size : f.prod = Fintype.card G) (small : A.card ≤ 250)
    (hf : IsZeroSumFree A) (pass : Admissible h A adj) (k : ℕ) :
    Accurate h A rows k (route adj f.prod k) := by
  intro B sub rs a u inside need keys state
  rw [route]
  split
  case isFalse =>
    exact visit_complete h ok size small hf pass k _ sub _ _ _ inside need keys state
  rename_i fit
  obtain ⟨cap,low,lim,_⟩ := fit
  have entry := encoded h cap low state
  rw [← need] at entry ⊢
  exact vector_false h (x := encodeState (A \ B).card a u) size ok cap hf sub (by omega) lim inside keys (by decide : 0 < 1) entry

#print axioms route_complete

end Arxiv.«2612.03591».Exhaust.Batch
