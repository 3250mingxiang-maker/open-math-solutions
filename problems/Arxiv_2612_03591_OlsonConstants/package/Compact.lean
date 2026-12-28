/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Slide
public import Stamp

/-!
# Compacting the surviving blocks by a checked sequence of shifts
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def trim (l y : ℕ) : Option (ℕ × ℕ) :=
  if y = 0 ∨ (y >>> (288*l)) ≠ 0 then none
  else some (l,readAt l 0 263 y)

def arrange (m a x tally l turns : ℕ) :=
  trim l (slide m (mark m a x tally) turns)

/-- Hints computed by summing the vacant positions up to each block.
The proof of retention permits arbitrary placement hints. -/
def hints (m a : ℕ) :=
  let d := stripe m - a
  let last := 288*m
  let tally := ((d <<< last) - d) / lowOnes 288 % (1 <<< last)
  (tally,m-(tally >>> (last-288)))

def height (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if m ≤ 1 then 0 else 1 + height ((m+1)/2) k

def compact (n k m x : ℕ) : Option (ℕ × ℕ) :=
  let a := keep n k m x
  if a = 0 then some (0,0) else
    let h := hints m a
    arrange m a x h.1 h.2 (height m 24)

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}
  {a l turns : ℕ} {w : ℕ × ℕ}

theorem trim_state (cap : f.prod ≤ 128)
    (nz : frame j y ≠ 0) (rep : Represents h P t (frame j y))
    (pass : trim l y = some w) :
    ∃ i < w.1, Represents h P t (frame i w.2) := by
  unfold trim at pass
  split at pass
  · contradiction
  rename_i test
  have hi := within_new (not_not.mp (not_or.mp test).2) nz
  obtain rfl := Option.some.inj pass
  refine ⟨j,hi,via_bits h cap rep ?_⟩
  intro i li
  rw [read_frame _ (by decide) hi,field_bit,zero_add,decide_eq_true li,Bool.and_true]

theorem arrange_live (cap : f.prod ≤ 128) (step : j < m)
    (sel : Selector m a) (onBit : frame j a = 1)
    (sub : P ⊆ A) (free : IsZeroSumFree A)
    (rep : Represents h P t (frame j x)) (pass : arrange m a x y l turns = some w) :
    ∃ i < w.1, Represents h P t (frame i w.2) := by
  have start := mark_state h cap step sel onBit rep y
  have live := state_nonzero h sub free start
  have ok : slide m (mark m a x y) turns ≠ 0 := by
    intro bad
    simp [arrange,bad,trim] at pass
  obtain ⟨i,hi⟩ := (slide_ok (mark_marked x y sel) ok).2 j live
  unfold arrange at pass
  refine trim_state h (j := i) cap ?_ ?_ pass
  · rwa [hi]
  rwa [hi]

theorem compact_live [Fintype G] (size : f.prod = Fintype.card G)
    (cap : f.prod ≤ 128) (step : j < m) (small : t ≤ 42)
    (left : t ≤ k) (high : k ≤ 85) (free : IsZeroSumFree A) (sub : P ⊆ A)
    (need : (A \ P).card = t) (rep : Represents h P t (frame j x))
    (pass : compact f.prod k m x = some w) :
    ∃ i < w.1, Represents h P t (frame i w.2) := by
  have onBit := keep_state h size cap step small left high free sub need rep
  have nz : keep f.prod k m x ≠ 0 := by
    intro bad
    rw [bad,frame_zero] at onBit
    contradiction
  rw [compact,ite_eq_right nz] at pass
  exact arrange_live h cap step (masked _ _) onBit sub free rep pass

#print axioms trim_state
#print axioms arrange_live
#print axioms compact_live

end Arxiv.«2612.03591».Exhaust.Batch
