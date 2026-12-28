/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SelectBranch
public import Compact

/-!
# A simultaneous search that preserves all possible completions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 240000

def proceed (m : ℕ) (q : Option (ℕ × ℕ)) (next : ℕ → ℕ → Bool) :=
  if m = 0 then true else
    match q with
    | none => false
    | some w => next w.1 w.2

theorem proceed_bad {m : ℕ} {q : Option (ℕ × ℕ)} {next : ℕ → ℕ → Bool}
    (live : 0 < m) (block : ∀ w, q = some w → next w.1 w.2 = false) :
    proceed m q next = false := by
  rw [proceed.eq_def,ite_eq_right live.ne']
  cases q with
  | none => rfl
  | some w => exact block w rfl

def vectorSearch (n : ℕ) (rows : List Row) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun m _ => m == 0)
    (fun r rs next m x => proceed m (compact n rs.length (m+m) (branch m x r)) next) rows

theorem vector_step (n m x : ℕ) (r : Row) (rs : List Row) :
    vectorSearch n (r::rs) m x =
      proceed m (compact n rs.length (m+m) (branch m x r)) (vectorSearch n rs) := rfl

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}
  {rs : List Row}

theorem vector_false [Fintype G] (size : f.prod = Fintype.card G)
    (ok : valid f rows = true) (cap : f.prod ≤ 128)
    (free : IsZeroSumFree A) (sub : P ⊆ A)
    (small : (A \ P).card ≤ 42) (high : rs.length ≤ 86)
    (inside : ∀ r ∈ rs, r ∈ rows) (keys : keysIn h A P rs)
    (step : j < m) (rep : Represents h P (A \ P).card (frame j x)) :
    vectorSearch f.prod rs m x = false := by
  induction rs generalizing j m x P with
  | nil => simp [vectorSearch,show m ≠ 0 by omega]
  | cons r rs ih =>
    rw [vector_step]
    refine proceed_bad (by omega) ?_
    intro w exec
    obtain ⟨B,part,smaller,next,i,lo,state⟩ :=
      select_branch h ok (inside _ List.mem_cons_self) step cap free sub keys rep
    have enough := positions h (rep_inj h free) (rs := rs) next
    rw [List.length_cons] at high
    obtain ⟨p,off,hold⟩ := compact_live h size cap lo (smaller.trans small) enough
      (by omega) free part rfl state exec
    exact ih part (smaller.trans small) (by omega)
      (fun s u => inside s (List.mem_cons_of_mem _ u)) next off hold

#print axioms proceed_bad
#print axioms vector_step
#print axioms vector_false

end Arxiv.«2612.03591».Exhaust.Batch
