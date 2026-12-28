/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BatchRoute

/-!
# Splitting the largest tasks into independently checkable searches
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000

inductive Guide where
  | stop
  | fork (skip take : Guide)

structure Position where
  left : ℕ
  available : List Row
  support : ℕ
  unique : ℕ

def explore (adj : ℕ → ℕ → Bool) : Guide → ℕ → List Row → ℕ → ℕ → List Position
  | .fork l t,k,r::rs,a,u =>
    let z := extendState a u r
    explore adj l k rs a u ++
      explore adj t (k-1) (rs.filter fun s => adj r.tag s.tag) z.1 z.2
  | _,k,rs,a,u => [⟨k,rs,a,u⟩]

def passed (adj : ℕ → ℕ → Bool) (n : ℕ) (st : Position) : Bool :=
  decide (st.available.length < st.left) ||
    (!(viable n st.left st.support st.unique) ||
      route adj n st.left st.available st.support st.unique)

def clear (adj : ℕ → ℕ → Bool) (n k : ℕ) (rs : List Row) (a u : ℕ) (g : Guide) : Bool :=
  (explore adj g k rs a u).all (passed adj n)

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {a u k : ℕ} {rows rs : List Row} {adj : ℕ → ℕ → Bool}

theorem final_position (ok : valid f rows = true) (size : f.prod = Fintype.card G)
    (small : A.card ≤ 250) (hf : IsZeroSumFree A) (pass : Admissible h A adj)
    (sub : P ⊆ A) (inside : ∀ r ∈ rs, r ∈ rows)
    (need : (A \ P).card = k) (keys : keysIn h A P rs)
    (state : Accounts h (representative h) P a u) :
    passed adj f.prod ⟨k,rs,a,u⟩ = false := by
  have test := viable_state h size small hf sub state
  have count := positions h (rep_inj h hf) (rs := rs) keys
  rw [need] at test count
  have child := route_complete h ok size small hf pass k P sub rs a u inside need keys state
  simp [passed,not_lt.mpr count,test,child]

#print axioms final_position

end Arxiv.«2612.03591».Exhaust.Batch
