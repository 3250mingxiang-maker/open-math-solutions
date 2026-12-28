/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Climb
public import PackTests

/-!
# Allowing the number of height-zero terms to affect the construction
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def variablePack (m h L k b : ℕ) : Bool :=
  let n := k-b
  let g := groundLimit b
  let j := rounds h 13 (h-g)
  decide (h < g ∨ L*h < n) ||
    (twoBlockTest h L n && repaid m h k (2*L)) ||
    (fillTest h L n g j && repaid m h k ((j+1)*L)) ||
    (decide (L ≤ 9) && (List.range 4).any fun t =>
      climbTest h L n g j t && repaid m h k ((j+1)*L+t*(L-1))) ||
    options.any (fun arg => bandTest m h L k n arg.1 arg.2.1 arg.2.2)

def fullPack (m h L k : ℕ) : Bool :=
  packTest m h L k ||
    (List.range (betterCap h+1)).all fun b => variablePack m h L k b

def fullSize (h L : ℕ) : ℕ := max 80 (8*L*h/11+1)

def fullColumn (h : ℕ) : Bool :=
  (List.range (285/h)).all fun i => fullPack 187 h (i+1) (fullSize h (i+1))

theorem full_member {h L : ℕ} (ph : 0 < h) (pl : 1 ≤ L)
    (bound : L*h ≤ 285) (test : fullColumn h = true) :
    fullPack 187 h L (fullSize h L) = true := by
  have le : L ≤ 285/h := (Nat.le_div_iff_mul_le ph).mpr bound
  have hi : L-1 ∈ List.range (285/h) := List.mem_range.mpr (by omega)
  have pass := List.all_eq_true.mp test (L-1) hi
  rwa [Nat.sub_add_cancel pl] at pass

#print axioms full_member

end Arxiv.«2612.03591».Threshold
