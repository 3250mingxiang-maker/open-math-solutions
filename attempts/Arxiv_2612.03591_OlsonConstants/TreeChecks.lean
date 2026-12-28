/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import GuidedThird

/-!
# Combining catalogue checks to exclude a given cardinality
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000

variable {f : List ℕ} {k key : ℕ} {rows : List Row} {p : Plan}

def groupCheck (f : List ℕ) (k key : ℕ) (rows : List Row) (p : Plan) (u t : ℕ) : Bool :=
  (((tasks f rows p).drop u).take t).all
    (fun arg => (catalogue f.prod k key rows p arg .stop).all id)

structure Done (f : List ℕ) (k key : ℕ) (rows : List Row) (p : Plan)
    (u t : ℕ) : Prop where
  ok : ∀ arg ∈ ((tasks f rows p).drop u).take t, ∃ g,
    (catalogue f.prod k key rows p arg g).all id = true

theorem batch_of {u t : ℕ}
    (a : groupCheck f k key rows p u t = true) : Done f k key rows p u t :=
  ⟨fun arg mem => ⟨.stop,List.all_eq_true.mp a arg mem⟩⟩

theorem merge_batches {u t v : ℕ} (a : Done f k key rows p u t)
    (b : Done f k key rows p (u+t) v) : Done f k key rows p u (t+v) := by
  constructor
  intro arg mem
  rw [List.take_add,List.drop_drop,List.mem_append] at mem
  exact mem.elim (a.ok arg) (b.ok arg)

theorem finish_batches {t : ℕ} (validRows : valid f rows = true)
    (maps : p.changes.all (validChange f) = true)
    (top : (tasks f rows p).length ≤ t)
    (checked : Done f k key rows p 0 t)
    (three : 3 ≤ k) (small : k ≤ 250) : Eliminated f k := by
  classical
  intro G _ _ size h A count hf
  obtain ⟨l,x,y,hx,hy,ne,best⟩ := least_pair h
    (show 2 ≤ A.card by omega) (priority p)
  obtain ⟨r,hr,i⟩ := List.mem_map.mp (rep_keys l hf validRows x hx)
  obtain ⟨s,hs,j⟩ := List.mem_map.mp (rep_keys l hf validRows y hy)
  obtain ⟨arg,mem,bad⟩ := missed_catalogue l validRows size (count.le.trans small)
    (three.trans count.ge) hf key hx hy ne hr hs i j maps best
  rw [count] at bad
  obtain ⟨g,yes⟩ := checked.ok arg (by rwa [List.drop_zero,List.take_of_length_le top])
  exact Bool.noConfusion ((bad g).symm.trans yes)

#print axioms batch_of
#print axioms merge_batches
#print axioms finish_batches

end Arxiv.«2612.03591».Exhaust.Batch
