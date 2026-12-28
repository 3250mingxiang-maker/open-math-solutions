/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PatternReserve
public import Climb

/-!
# Height patterns for two progression bounds with at least 62 terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def routes : List (ℕ × ℕ × List ℕ) :=
  [(0,1,[1,1]),(2,1,[4,2,1]),(2,2,[4,2,1]),(2,3,[4,2,1]),
    (2,1,[8,4,2,1]),(2,2,[8,4,2,1]),(1,1,[4,2,1]),
    (1,2,[4,2,1]),(1,3,[4,2,1]),(0,1,[4,2,1])]

def concretePack (m h L k b : ℕ) : Bool :=
  let n := k-b
  let g := max (groundLimit b) (Tariffs.proposed b)
  let j := rounds h 13 (h-g)
  decide (h < g ∨ L*h < n) ||
    (twoBlockTest h L n && repaid m h k (2*L)) ||
    (fillTest h L n g j && repaid m h k ((j+1)*L)) ||
    (decide (L ≤ 9) && (List.range 4).any fun t =>
      climbTest h L n g j t && repaid m h k ((j+1)*L+t*(L-1))) ||
    options.any (fun arg => bandTest m h L k n arg.1 arg.2.1 arg.2.2) ||
    routes.any (fun arg => seriesTest m h L k n arg.1 arg.2.1 arg.2.2)

def combinedPack (m h L k : ℕ) : Bool :=
  packTest m h L k ||
    (List.range (betterCap h+1)).all fun b => concretePack m h L k b

def splitSize (h L : ℕ) : ℕ := min (max 62 (10*L*h/13+1)) (max 80 (8*L*h/11+1))

def splitColumn (h : ℕ) : Bool :=
  (List.range (255/h)).all fun i => combinedPack 166 h (i+1) (splitSize h (i+1))

theorem split_member {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L)
    (bound : L*h ≤ 255) (test : splitColumn h = true) :
    combinedPack 166 h L (splitSize h L) = true := by
  have le : L ≤ 255/h := (Nat.le_div_iff_mul_le ph).mpr bound
  have hi : L-1 ∈ List.range (255/h) := List.mem_range.mpr (by omega)
  have pass := List.all_eq_true.mp test (L-1) hi
  rwa [Nat.sub_add_cancel pl] at pass

#print axioms split_member

end Arxiv.«2612.03591».Threshold
