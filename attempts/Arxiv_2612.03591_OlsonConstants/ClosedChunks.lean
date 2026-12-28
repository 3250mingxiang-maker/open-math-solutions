/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Segments

/-!
# Joining successful checks without unfolding their Boolean calculations
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

variable {f : List ℕ} {k key : ℕ} {rows : List Row} {p : Plan}

structure Completed (f : List ℕ) (k key : ℕ) (rows : List Row) (p : Plan)
    (u t : ℕ) : Prop where
  ok : chunk f k key rows p u t = true

theorem piece_of {u t : ℕ}
    (a : chunk f k key rows p u t = true) : Completed f k key rows p u t :=
  ⟨a⟩

theorem merge_checks {u t v : ℕ} (a : Completed f k key rows p u t)
    (b : Completed f k key rows p (u+t) v) : Completed f k key rows p u (t+v) :=
  ⟨combine a.ok b.ok⟩

theorem consume {t : ℕ} (validRows : valid f rows = true)
    (maps : p.changes.all (validChange f) = true)
    (top : (tasks f rows p).length ≤ t) (checked : Completed f k key rows p 0 t)
    (three : 3 ≤ k) (small : k ≤ 250) : Eliminated f k :=
  from_chunks validRows maps top checked.ok three small

#print axioms piece_of
#print axioms merge_checks
#print axioms consume

end Arxiv.«2612.03591».Exhaust.Orbit
