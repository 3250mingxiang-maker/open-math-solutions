/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RateChain

/-!
# Checking all possible densities for a given boundary loss
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth

open Lift

structure Cell where
  high : ℕ
  bound : ℕ
  moves : List Mark

/-- The rate in the table is given in thousandths of the set size. -/
structure Line where
  rate : ℕ
  cells : List Cell

def verified (p : Parameters) (r : ℕ) : ℕ → List Cell → Bool
  | y,[] => decide (5000 ≤ y)
  | y,w :: ws =>
    decide (y < w.high ∧ w.high ≤ 5000) &&
      climb p (10*r) w.high w.bound p.I 0 10000 w.moves && verified p r w.high ws

def legal (p : Parameters) (line : Line) : Bool :=
  decide (0 < line.rate ∧ p.I ≤ 20*line.rate) && verified p line.rate 0 line.cells

def admissible (b N c r : ℕ) : ℕ → List Cell → Bool
  | _,[] => true
  | y,w :: ws =>
    decide (100000*r*c ≤ w.bound*max (10000*b) (y*N)) && admissible b N c r w.high ws

def lookupRate (lines : List Line) (b N c : ℕ) : ℕ :=
  match lines.find? (fun w => admissible b N c w.rate 0 w.cells) with
  | none => 0
  | some w => w.rate

variable {p : Parameters} {r b N c n z y : ℕ} {ws : List Cell} {lines : List Line}

set_option maxHeartbeats 1400000

theorem find_cell (proof : verified p r y ws = true) (fit : admissible b N c r y ws = true)
    (size : b ≤ z) (order : N ≤ n) (start : y*n < 10000*z) (side : 2*z ≤ n) :
    ∃ w : Cell, w.high ≤ 5000 ∧ 10000*z ≤ w.high*n ∧ 10*r*c ≤ w.bound*z ∧
      climb p (10*r) w.high w.bound p.I 0 10000 w.moves = true := by
  induction ws generalizing y with
  | nil =>
    rw [verified,decide_eq_true_eq] at proof
    have := Nat.mul_le_mul_right n proof
    omega
  | cons w ws ih =>
    simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at proof
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at fit
    by_cases small : 10000*z ≤ w.high*n
    · have le : max (10000*b) (y*N) ≤ 10000*z :=
        max_le (by omega) ((Nat.mul_le_mul_left y order).trans start.le)
      have bound := fit.1.trans (Nat.mul_le_mul_left w.bound le)
      refine ⟨w,proof.1.1.2,small,?_,proof.1.2⟩
      nlinarith only [bound]
    · exact ih proof.2 fit.2 (by omega)

theorem lookup_valid (good : lines.all (legal p) = true)
    (nz : lookupRate lines b N c ≠ 0) :
    ∃ w, legal p w = true ∧ admissible b N c w.rate 0 w.cells = true ∧
      lookupRate lines b N c = w.rate := by
  unfold lookupRate at *
  split at nz <;> rename_i h
  · contradiction
  · have hit := List.find?_some h
    exact ⟨_,List.all_eq_true.mp good _ (List.mem_of_find?_eq_some h),hit,rfl⟩

#print axioms find_cell
#print axioms lookup_valid

end Arxiv.«2612.03591».Rates
