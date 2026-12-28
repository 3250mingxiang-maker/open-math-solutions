/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ThinSeed
public import RoundedSeed
public import Patterns

/-!
# Prescribed differences after the refined thin or rounded start
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

def leftCost (h L : ℕ) := if h = 1 then 2*L else (2+h%2)*L

def rightCost (h L : ℕ) := if h = 1 then 2*L else h*L

def strongStart (h L n : ℕ) : Bool :=
  if h = 1 then decide (2*L-1 < n*(n-1)/2)
  else decide (2 ≤ L ∧ L*(h/2)+1+h%2 < n)

theorem strong_start (box : Strip p A E f h L) (sub : D ⊆ E) (low : n ≤ D.card)
    (test : strongStart h L n = true) :
    Prepared p D f 1 (leftCost h L) (rightCost h L) := by
  unfold strongStart at test
  unfold leftCost rightCost
  split_ifs at test ⊢ with one
  · have le := Nat.choose_le_choose 2 low
    rw [Nat.choose_two_right] at le
    simpa using thin_seed box sub one ((of_decide_eq_true test).trans_le le)
  have := box.pos
  simp only [decide_eq_true_eq] at test
  rw [Nat.cast_mul,Nat.cast_mul h]
  exact rounded_seed box sub test.1 (by omega) (test.2.trans_le low)

def strongPattern (h L : ℕ) : List ℕ → ℕ → Bool
  | [],n => strongStart h L n
  | e :: es,n =>
    decide (1 ≤ e ∧ 2*e ≤ L ∧ e ≤ 1+es.sum ∧
        (2*(L*h) < 3*n ∨ (L+e)*h < 2*n)) &&
      strongPattern h L es (n-2)

theorem strong_pattern (box : Strip p A E f h L) (sub : D ⊆ E) (low : n ≤ D.card)
    {es : List ℕ} (test : strongPattern h L es n = true) :
    Prepared p D f (1+es.sum : ℕ) (leftCost h L+pairCost L es : ℕ)
      (rightCost h L+pairCost L es : ℕ) := by
  induction es generalizing n D with
  | nil =>
    simp only [List.sum_nil,pairCost,add_zero,Nat.cast_one]
    exact strong_start box sub low test
  | cons e es ih =>
    simp only [strongPattern,Bool.and_eq_true,decide_eq_true_eq] at test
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

#print axioms strong_start
#print axioms strong_pattern

end Arxiv.«2612.03591».Threshold
