/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Third

/-!
# Joining consecutive segments of the search
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

variable {f : List ℕ} {k key : ℕ} {rows : List Row} {p : Plan}

def chunk (f : List ℕ) (k key : ℕ) (rows : List Row) (p : Plan) (u t : ℕ) : Bool :=
  (((tasks f rows p).drop u).take t).all (tripleTest f.prod k key rows p)

theorem combine {u t v : ℕ}
    (a : chunk f k key rows p u t = true) (b : chunk f k key rows p (u+t) v = true) :
    chunk f k key rows p u (t+v) = true := by
  let jobs := tasks f rows p
  let ok := tripleTest f.prod k key rows p
  change ((jobs.drop u).take t).all ok = true at a
  change ((jobs.drop (u+t)).take v).all ok = true at b
  change ((jobs.drop u).take (t+v)).all ok = true
  rw [List.take_add,List.all_append,List.drop_drop,a,b]
  rfl

theorem from_chunks {t : ℕ} (validRows : valid f rows = true)
    (maps : p.changes.all (validChange f) = true)
    (top : (tasks f rows p).length ≤ t)
    (checked : chunk f k key rows p 0 t = true)
    (three : 3 ≤ k) (small : k ≤ 250) : Eliminated f k := by
  classical
  intro G _ _ size h A count hf
  obtain ⟨l,x,y,hx,hy,ne,best⟩ := least_pair h
    (show 2 ≤ A.card by omega) (priority p)
  obtain ⟨r,hr,i⟩ := List.mem_map.mp (rep_keys l hf validRows x hx)
  obtain ⟨s,hs,j⟩ := List.mem_map.mp (rep_keys l hf validRows y hy)
  obtain ⟨arg,mem,bad⟩ := third_element l validRows size (count.le.trans small)
    (three.trans count.ge) hf key hx hy ne hr hs i j maps best
  rw [chunk,List.drop_zero,List.take_of_length_le top] at checked
  rw [count,List.all_eq_true.mp checked arg mem] at bad
  contradiction

#print axioms combine
#print axioms from_chunks

end Arxiv.«2612.03591».Exhaust.Orbit
