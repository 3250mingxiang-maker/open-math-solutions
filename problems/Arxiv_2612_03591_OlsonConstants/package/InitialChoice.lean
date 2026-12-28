/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RoundedSeries
public import TripleEdge
public import Available
public import TwoMoving
public import OneMoving

/-!
# Checking a proposed construction at one kernel population
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

inductive InitialChoice where
  | basic
  | series (mode low : ℕ) (steps : List ℕ)
  | rounded (low : ℕ) (steps : List ℕ)
  | two (z k : ℕ)
  | one (j z k : ℕ)

abbrev Drawing := InitialChoice × List (ℕ × ℕ)

def chosen (h L n g : ℕ) (accept : ℕ → Bool) : InitialChoice → Bool
  | .basic => available accept h L n g
  | .series mode low steps => trySeries accept h L n mode low steps
  | .rounded low steps => tryRounded accept h L n low steps
  | .two z k =>
    decide (2 ≤ L ∧ L*(h+3) < 2*n) &&
      canExpand h L (n-4) z k && accept (2*L-1+widthCost L k)
  | .one j z k =>
    decide ((j = 0 ∨ 2*j-1+L*(h/2) ≤ n) ∧ L*(holes h (h-g) j+2)+2*j < n) &&
      canExpand h L (n-(2*j+2)) z k && accept ((j+1)*L+widthCost L k)

def drawAt (h L n g B : ℕ) (s : Drawing) : Bool :=
  chosen h L n g (fun v => decide (lowerTriple h L n (lowerMany h L n s.2 v) ≤ B)) s.1


variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

theorem chosen_sound (box : Strip p A E f h L) (low : n ≤ E.card)
    (ground : g ≤ (sums (A \ E) id).card) (upper : (sums (A \ E) id).card ≤ h)
    {accept : ℕ → Bool} {s : InitialChoice} (test : chosen h L n g accept s = true) :
    ∃ v : ℕ, accept v = true ∧ Covers p A f v (weight A f-v) := by
  cases s with
  | basic => exact available_seed box low ground upper test
  | series mode l steps => exact try_series_sound (mode := mode) (low := l) (steps := steps) box low test
  | rounded l steps => exact rounded_series (low := l) (steps := steps) box low test
  | two z k =>
    simp only [chosen,Bool.and_eq_true,decide_eq_true_eq] at test
    exact ⟨_,test.2,double_seed box low test.1.1.1 test.1.1.2 test.1.2⟩
  | one j z k =>
    simp only [chosen,Bool.and_eq_true,decide_eq_true_eq] at test
    exact ⟨_,test.2,after_seed box ground low test.1.1.1 test.1.1.2 test.1.2⟩

theorem draw_at (box : Strip p A E f h L) (low : n ≤ E.card)
    (ground : g ≤ (sums (A \ E) id).card) (upper : (sums (A \ E) id).card ≤ h)
    {s : Drawing} (test : drawAt h L n g B s = true) :
    Covers p A f B (weight A f-B) := by
  unfold drawAt at test
  obtain ⟨v,small,seed⟩ := chosen_sound box low ground upper test
  have le := of_decide_eq_true small
  exact (lower_triple box low (lower_many box low seed s.2)).restrict (by omega) (by omega)

#print axioms chosen_sound
#print axioms draw_at

end Arxiv.«2612.03591».Threshold
