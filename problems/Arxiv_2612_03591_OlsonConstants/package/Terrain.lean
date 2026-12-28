/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Overhead
public import Itinerary

/-!
# Finite arithmetic for the three ways of starting an interval
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

/-- Maximum number of terms allowed at height zero. -/
def headCap (h : ℕ) : ℕ :=
  min (h/2) (if h = 13 then 4 else Nat.sqrt ((if h ≤ 47 then 2 else 5)*h))

def bottom (h L : ℕ) : ℕ := max 119 (10*L*h/13+1)

/-- Upper bound on the remaining deficiency after j choices. -/
def holes (h d : ℕ) : ℕ → ℕ
  | 0 => d
  | j+1 =>
    let r := holes h d j
    r*r/h

def rounds (h : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | j+1,d => if d = 0 then 0 else rounds h j (d*d/h)+1

def charging (h k a B : ℕ) : Bool :=
  let m := max 300 k
  let x := excess m h a B
  decide (1 ≤ B ∧ 5*Fee h a k B + 3*((k : ℤ)+1)*(k+2) < 5*(k : ℤ)^2 ∧
    (x < 0 ∨ (5*h < m ∧ x ≤ 11*m)))

def twoBlockTest (h L n : ℕ) : Bool :=
  let b := L*h+4*h+7
  let s := (2*n-b)/2
  decide (b ≤ 2*n ∧ 2*h*(L-1) < (s+1)*(s+1+h))

/-- First use r low terms in [l,w] as a reserve. The p pairs give
    initial width 1+g. Use a row of (h+1)/2+3 further terms. -/
def rowTest (h L n p g r l w : ℕ) : Bool :=
  let d := n-r-2*p
  decide (1 ≤ l ∧ l ≤ w ∧ w ≤ L ∧ 2 ≤ p ∧ 2*p ≤ L ∧
    (L-w+(l-1))*h+r ≤ n ∧
    w ≤ 1+g ∧ L ≤ 1+g+r*l ∧
    (2*(L*h) < 3*(d+2) ∨ 4 ≤ h ∧ (L+p)*h < 2*(d+2*p)) ∧ L*((h+1)/2+2) < d ∧
    4*h*(((h+1)/2+p)*L-g) ≤ n*n+h*n)

def fillTest (h L n g j : ℕ) : Bool :=
  decide (L ≤ 3 ∧ 2 ≤ h ∧ (L-1)*h < n ∧
    2*j+1+L*(h/2)+(L-1) ≤ n ∧ holes h (h-g) j = 0)

def levelTest (h L k a j : ℕ) : Bool :=
  fillTest h L (k-a) 1 j ||
    (let i := rounds h 13 (h-11)
     fillTest h L (k-9) 1 j && fillTest h L (k-a) 11 i && decide (i ≤ j))

def layoutTest (h L : ℕ) : Bool :=
  let k := bottom h L
  let a := headCap h
  let n := k-a
  let j := rounds h 13 (h-1)
  decide (n > L*h) ||
    (twoBlockTest h L n && charging h k a (2*L)) ||
    (rowTest h L n 2 3 (L-4) 1 4 && charging h k a (5*L-3)) ||
    (rowTest h L n 3 6 2 3 7 && charging h k a (6*L-6)) ||
    (levelTest h L k a j && charging h k a ((j+1)*L))

def columnTest (h : ℕ) : Bool :=
  (List.range (649/h)).all fun i => layoutTest h (i+1)

theorem column_member {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L)
    (bound : L*h ≤ 649) (test : columnTest h = true) :
    layoutTest h L = true := by
  have le : L ≤ 649/h := (Nat.le_div_iff_mul_le ph).mpr bound
  have hi : L-1 ∈ List.range (649/h) := List.mem_range.mpr (by omega)
  have pass := List.all_eq_true.mp test (L-1) hi
  rwa [Nat.sub_add_cancel pl] at pass

#print axioms column_member

end Arxiv.«2612.03591».Threshold
