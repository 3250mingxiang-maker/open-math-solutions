/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Sixteen
public import RefineEnd

/-!
# Numerical alternatives for intervals with at least eighty terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def crossedTest (h L n p g r l w : ℕ) : Bool :=
  let d := n-r-2*p
  decide (1 ≤ l ∧ l ≤ w ∧ w ≤ L ∧ 2 ≤ p ∧ 2*p ≤ L ∧
    (L-w+(l-1))*h+r ≤ n ∧
    w ≤ 1+g ∧ L ≤ 1+g+r*l ∧
    (2*(L*h) < 3*(d+2) ∨ 4 ≤ h ∧ (L+p)*h < 2*(d+2*p)) ∧ L*(h+1) < 2*d ∧
    4*h*((h+p)*L-g) ≤ n*n+h*n)

def repaid (m h k B : ℕ) : Bool :=
  let a := betterCap h
  decide (5*Fee h a k B + 3*((k : ℤ)+1)*(k+2) < 5*(k : ℤ)^2) &&
    tighten (max m k) h a 3 B

def bandTest (m h L k n i l : ℕ) (dual : Bool) : Bool :=
  let g := if i = 2 then 3 else if i = 3 then 6 else 10
  let w := 1+g
  let r := (L-w+l-1)/l
  decide (i = 2 ∨ i = 3 ∨ i = 4) &&
    if dual then
      crossedTest h L n i g r l w && repaid m h k ((2+i)*L-g)
    else
      rowTest h L n i g r l w && repaid m h k ((3+i)*L-g)

def options : List (ℕ × ℕ × Bool) :=
  [(2,1,false),(3,3,false),(2,1,true),(3,2,true),
    (3,1,true),(3,3,true),(2,2,true),(2,3,false),
    (2,2,false),(2,3,true),(3,1,false),(3,2,false),
    (4,1,true),(4,2,true),(4,3,true)]

def testLevels (h L k a j : ℕ) : Bool :=
  decide (L ≤ 3) &&
  ((fillTest h L (k-a) 1 j) ||
    (List.range (a+1)).all (fun b =>
      let g := groundLimit b
      let i := rounds h 13 (h-g)
      decide (h < g ∨ L*h < k-b) ||
        (decide (i ≤ j) && fillTest h L (k-b) g i)))

def packTest (m h L k : ℕ) : Bool :=
  let a := betterCap h
  let n := k-a
  let j := rounds h 13 (h-1)
  decide (L*h < n) ||
    (twoBlockTest h L n && repaid m h k (2*L)) ||
    (testLevels h L k a j && repaid m h k ((j+1)*L)) ||
    options.any (fun arg => bandTest m h L k n arg.1 arg.2.1 arg.2.2)

def baseSize (h L : ℕ) : ℕ := max 80 (10*L*h/13+1)

def packedColumn (h : ℕ) : Bool :=
  (List.range (389/h)).all fun i => packTest 141 h (i+1) (baseSize h (i+1))

theorem packed_member {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L)
    (bound : L*h ≤ 389) (test : packedColumn h = true) :
    packTest 141 h L (baseSize h L) = true := by
  have le : L ≤ 389/h := (Nat.le_div_iff_mul_le ph).mpr bound
  have hi : L-1 ∈ List.range (389/h) := List.mem_range.mpr (by omega)
  have pass := List.all_eq_true.mp test (L-1) hi
  rwa [Nat.sub_add_cancel pl] at pass

#print axioms packed_member

end Arxiv.«2612.03591».Threshold
