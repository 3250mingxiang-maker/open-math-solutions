/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TrimFibre
public import Crossed
public import RowPairing

/-!
# A height pattern with freely chosen positive differences
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

def firstCost (L mode : ℕ) : ℕ :=
  if mode = 0 then 3*L else if mode = 1 then 2*L else L+1

def otherCost (h L mode : ℕ) : ℕ :=
  if mode = 0 then ((h+1)/2)*L else if mode = 1 then h*L else (2*h-1)*(L+1)

def founders (h L mode n : ℕ) : Bool :=
  if mode = 0 then decide (L*((h+1)/2+2) < n)
  else if mode = 1 then decide (2 ≤ L ∧ L*(h+1) < 2*n)
  else decide ((L+1)*h+4 ≤ 2*n)

def pairCost (L : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: es => pairCost L es + (L-e)

def patternTest (h L mode : ℕ) : List ℕ → ℕ → Bool
  | [],n => founders h L mode n
  | e :: es,n =>
    decide (1 ≤ e ∧ 2*e ≤ L ∧ e ≤ 1+es.sum ∧
        (2*(L*h) < 3*n ∨ (L+e)*h < 2*n)) &&
      patternTest h L mode es (n-2)

theorem founders_sound (box : Strip p A E f h L) (sub : D ⊆ E) (low : n ≤ D.card)
    (test : founders h L m n = true) :
    Prepared p D f 1 (firstCost L m) (otherCost h L m) := by
  unfold founders at test
  unfold firstCost otherCost
  split_ifs at test ⊢
  · simp only [decide_eq_true_eq] at test
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using selected_row box sub (by omega)
  · simp only [decide_eq_true_eq] at test
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using crossed_seed box sub test.1 (by omega)
  · simp only [decide_eq_true_eq] at test
    rw [Nat.cast_mul,Nat.cast_sub (by have := box.pos; omega)]
    push_cast
    exact single_height box sub (by omega)

theorem pattern_sound (box : Strip p A E f h L) (sub : D ⊆ E) (low : n ≤ D.card)
    {es : List ℕ} (test : patternTest h L m es n = true) :
    Prepared p D f (1+es.sum : ℕ) (firstCost L m+pairCost L es : ℕ)
      (otherCost h L m+pairCost L es : ℕ) := by
  induction es generalizing n D with
  | nil =>
    simp only [List.sum_nil,pairCost,add_zero,Nat.cast_one]
    exact founders_sound box sub low test
  | cons e es ih =>
    simp only [patternTest,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨lo,hi,fit,dense⟩,test⟩ := test
    have diff : ∃ i ∈ D, ∃ j ∈ D, (f j).2 = (f i).2+(e : ℤ) := by
      rcases dense with dense|dense
      · exact height_difference box sub (by omega) (by omega) (by omega)
      · exact exact_difference box sub (by omega) (by omega) (by rw [Int.toNat_natCast]; omega)
    obtain ⟨i,hi',j,hj,eq⟩ := diff
    have bound : n-2 ≤ ((D.erase i).erase j).card := by
      have := pred_card_le_card_erase (s := D.erase i) (a := j)
      have := card_erase_of_mem hi'
      omega
    have recov := ih ((erase_subset _ _).trans ((erase_subset _ _).trans sub)) bound test
    have seed := adjoin_choice box sub hi' hj eq (by omega) (by omega) recov
    rw [List.sum_cons,pairCost]
    convert seed using 1 <;> omega

#print axioms founders_sound
#print axioms pattern_sound

end Arxiv.«2612.03591».Threshold
