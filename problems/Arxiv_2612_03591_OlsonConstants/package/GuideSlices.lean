/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TreeChecks

/-!
# Checking an individual catalogue in pieces
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000

variable {f : List ℕ} {k key : ℕ} {rows : List Row} {p : Plan}
  {g : Guide} {u t start len extra : ℕ}

def interval (f : List ℕ) (k key : ℕ) (rows : List Row) (p : Plan) (u t : ℕ)
    (g : Guide) (start len : ℕ) : Bool :=
  (((tasks f rows p).drop u).take t).all fun arg =>
    (((catalogue f.prod k key rows p arg g).drop start).take len).all id

structure Read (f : List ℕ) (k key : ℕ) (rows : List Row) (p : Plan)
    (u t : ℕ) (g : Guide) (start len : ℕ) : Prop where
  ok : ∀ arg ∈ ((tasks f rows p).drop u).take t,
    (((catalogue f.prod k key rows p arg g).drop start).take len).all id = true

theorem read_of (a : interval f k key rows p u t g start len = true) :
    Read f k key rows p u t g start len :=
  ⟨List.all_eq_true.mp a⟩

theorem read_both (a : Read f k key rows p u t g start len)
    (b : Read f k key rows p u t g (start+len) extra) :
    Read f k key rows p u t g start (len+extra) := by
  constructor
  intro arg mem
  rw [List.take_add,List.all_append,List.drop_drop,a.ok arg mem,b.ok arg mem]
  rfl

def covers (f : List ℕ) (k key : ℕ) (rows : List Row) (p : Plan) (u t : ℕ)
    (g : Guide) (len : ℕ) : Bool :=
  (((tasks f rows p).drop u).take t).all fun arg =>
    decide ((catalogue f.prod k key rows p arg g).length ≤ len)

theorem close_guide (a : Read f k key rows p u t g 0 len)
    (b : covers f k key rows p u t g len = true) :
    Done f k key rows p u t := by
  constructor
  intro arg mem
  refine ⟨g,?_⟩
  have bound : (catalogue f.prod k key rows p arg g).length ≤ len :=
    of_decide_eq_true (List.all_eq_true.mp b arg mem)
  have ok := a.ok arg mem
  rwa [List.drop_zero,List.take_of_length_le bound] at ok

#print axioms read_of
#print axioms read_both
#print axioms close_guide

end Arxiv.«2612.03591».Exhaust.Batch
