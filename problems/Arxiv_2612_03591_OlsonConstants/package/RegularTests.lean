/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Upgrade
public import Combined

/-!
# Intervals with a general acceptance test and the budget 33 times the size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def estimatePlan (h : ℕ) : ℕ × List (ℕ × ℕ) :=
  if h ≤ 1 then (470,[(73,5),(0,73)]) else
  if h ≤ 2 then (234,[(36,5),(0,36)]) else
  if h ≤ 3 then (156,[(24,5),(0,24)]) else
  if h ≤ 4 then (151,[(19,6),(0,20)]) else
  if h ≤ 5 then (126,[(19,5),(0,14)]) else
  if h ≤ 6 then (116,[(16,5),(0,14)]) else
  if h ≤ 7 then (106,[(11,9),(17,4),(0,14)]) else
  if h ≤ 8 then (96,[(12,7),(13,4),(0,9)]) else
  if h ≤ 9 then (96,[(13,6),(10,5),(0,7)]) else
  if h ≤ 10 then (78,[(10,6),(8,5),(0,7)]) else
  if h ≤ 13 then (78,[(9,7),(9,5),(0,6)]) else
  if h ≤ 14 then (73,[(7,8),(8,5),(0,6)]) else
  if h ≤ 15 then (68,[(7,8),(8,5),(0,6)]) else
  if h ≤ 16 then (63,[(7,7),(6,6),(0,6)]) else
  if h ≤ 17 then (58,[(7,7),(5,7),(0,6)]) else
  if h ≤ 18 then (58,[(7,7),(6,6),(0,4)]) else
  if h ≤ 19 then (53,[(6,6),(0,4)]) else
  if h ≤ 20 then (41,[(5,6),(0,4)]) else
  if h ≤ 21 then (41,[(5,6),(0,3)]) else
  if h ≤ 22 then (37,[(5,6),(0,3)]) else
  if h ≤ 23 then (37,[(0,4)]) else
  if h ≤ 25 then (33,[(0,3)]) else
  if h ≤ 26 then (37,[(0,4)]) else
  if h ≤ 29 then (32,[(0,3)]) else
  if h ≤ 33 then (32,[(0,2)]) else
  if h ≤ 39 then (28,[(0,2)]) else
  if h ≤ 42 then (19,[(0,2)]) else
  if h ≤ 72 then (18,[(0,1)]) else
  if h ≤ 114 then (20,[(0,1)]) else
  (0,[])

def withinFee (m h k d B : ℕ) : Bool :=
  let a := betterCap h
  decide (Fee h a k B < (d : ℤ)*k) && cleared m h a (estimatePlan h) B

def trySeries (accept : ℕ → Bool) (h L n mode low : ℕ) (steps : List ℕ) : Bool :=
  let w := min L (1+steps.sum)
  let r := (L-w+low-1)/low
  let B := firstCost L mode+pairCost L steps
  decide (1 ≤ low ∧ low ≤ w ∧ (L-w+(low-1))*h+r ≤ n ∧
    L ≤ 1+steps.sum+r*low ∧ 4*h*(otherCost h L mode+pairCost L steps) ≤ n*n+h*n) &&
    patternTest h L mode steps (n-r) && accept B

def seriesList : List (ℕ × ℕ × List ℕ) :=
  [(0,1,[1]),(1,1,[2,1]),(1,1,[4,2,1]),(0,1,[2,1]),
    (2,1,[4,2,1]),(1,2,[4,2,1]),(1,1,[1]),(0,2,[2,1]),
    (2,2,[8,4,2,1]),(2,3,[8,4,2,1]),(0,1,[1,1]),(2,2,[4,2,1]),
    (2,4,[8,4,2,1]),(1,4,[4,2,1]),(1,3,[4,2,1]),(1,1,[3,2,1]),
    (2,1,[8,4,2,1]),(2,1,[2,1]),(2,5,[8,4,2,1]),(2,6,[8,4,2,1]),
    (2,7,[8,4,2,1]),(1,2,[3,2,1]),(0,3,[2,1])]

def available (accept : ℕ → Bool) (h L n g : ℕ) : Bool :=
  let j := rounds h 13 (h-g)
  decide (h < g ∨ L*h < n) ||
    (twoBlockTest h L n && accept (2*L)) ||
    (fillTest h L n g j && accept ((j+1)*L)) ||
    (decide (L ≤ 9) && (List.range 4).any fun t =>
      climbTest h L n g j t && accept ((j+1)*L+t*(L-1))) ||
    seriesList.any (fun arg => trySeries accept h L n arg.1 arg.2.1 arg.2.2)

def packAt (accept : ℕ → Bool) (h L k : ℕ) : Bool :=
  available accept h L (k-betterCap h) 1 ||
    (List.range (betterCap h+1)).all fun b =>
      available accept h L (k-b) (max (groundLimit b) (Tariffs.proposed b))

def regularSize (h L : ℕ) : ℕ := min (max 52 (10*L*h/13+1)) (max 80 (40*L*h/57+1))

def regularPack (h L : ℕ) : Bool :=
  let k := regularSize h L
  packAt (withinFee 147 h k 33) h L k

def regularColumn (h : ℕ) : Bool :=
  (List.range (235/h)).all fun i => regularPack h (i+1)

theorem regular_member {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L)
    (bound : L*h ≤ 235) (test : regularColumn h = true) :
    regularPack h L = true := by
  have le : L ≤ 235/h := (Nat.le_div_iff_mul_le ph).mpr bound
  have hi : L-1 ∈ List.range (235/h) := List.mem_range.mpr (by omega)
  have pass := List.all_eq_true.mp test (L-1) hi
  rwa [Nat.sub_add_cancel pl] at pass

#print axioms regular_member

end Arxiv.«2612.03591».Threshold
