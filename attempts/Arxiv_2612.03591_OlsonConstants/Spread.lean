/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Traverse

/-!
# Bit operations on parallel instances of the signed search

Block j has positions n*j through n*j+n-1. Each block will be a separate
choice of the initial directions. A shift uses only its own block.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

def tops (n : ℕ) := (1 <<< n) - 1

def spread (n a : ℕ) : ℕ → ℕ
  | 0 => a &&& tops n
  | j+1 =>
    let b := spread n a j
    b ||| (b <<< (n * (1 <<< j)))

def extend (n b : ℕ) (lane : Lane) : Lane :=
  ⟨lane.left,lane.right,spread n ((lane.keep >>> lane.left) <<< lane.left) b⟩

def inflate (n b : ℕ) (row : Row) : Row := ⟨row.tag,row.lanes.map (extend n b)⟩

theorem top_bit (n i : ℕ) : (tops n).testBit i = decide (i < n) := by
  simp [tops,Nat.one_shiftLeft]

theorem below {n j t y : ℕ} (hy : y < n) (hj : j < t) : n*j+y < n*t := by
  have h := Nat.mul_le_mul_left n (show j+1 ≤ t from hj)
  rw [mul_add,mul_one] at h
  omega

theorem above {n j t y : ℕ} (hj : t ≤ j) : n*t ≤ n*j+y :=
  (Nat.mul_le_mul_left n hj).trans (Nat.le_add_right _ _)

theorem offset {n j t y : ℕ} (hj : t ≤ j) : n*j+y - n*t = n*(j-t)+y := by
  have := Nat.mul_le_mul_left n hj
  rw [Nat.mul_sub]
  omega

theorem spread_bit {n a b j y : ℕ} (hy : y < n) :
    (spread n a b).testBit (n*j+y) = (decide (j < 2^b) && a.testBit y) := by
  induction b generalizing j with
  | zero =>
    by_cases hj : j = 0
    · simp [hj,spread,top_bit,hy]
    have ht : n ≤ n*j+y := by simpa using above (n := n) (y := y) (show 1 ≤ j by omega)
    simp [spread,top_bit,not_lt.mpr ht,hj]
  | succ b ih =>
    rw [spread,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.one_shiftLeft,ih,pow_succ]
    by_cases hj : j < 2^b
    · have he := below hy hj
      simp [hj,not_le.mpr he,show j < 2^b*2 by omega]
    · have ht := le_of_not_gt hj
      rw [offset ht,ih]
      simp [hj,above (n := n) (y := y) ht,show j-2^b < 2^b ↔ j < 2^b*2 by omega]

theorem parallel_move {n b j y : ℕ} (hj : j < 2^b) (hy : y < n) (a : ℕ) (ls : List Lane) :
    (move a (ls.map (extend n b))).testBit (n*j+y) = true ↔
      ∃ x ∈ readers y ls, a.testBit (n*j+x) = true := by
  induction ls with
  | nil => simp [move,readers]
  | cons l ls ih =>
    rw [List.map_cons,move,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [extend,Nat.testBit_and,spread_bit hy,decide_eq_true hj,Bool.true_and,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight,readers]
    by_cases hl : l.left ≤ y
    · have h₁ : l.left ≤ n*j+y := by omega
      have h₂ : l.right+(n*j+y-l.left) = n*j+(l.right+(y-l.left)) := by omega
      simp [hl,h₁,h₂]
      by_cases hk : l.keep.testBit y = true <;> simp [hk]
    · simp [hl]

variable {f : List ℕ} {G : Type*} [AddCommGroup G] (h : Labels f G)

theorem parallel_shift {rs : List Row} (ok : valid f rs = true)
    {r : Row} (hr : r ∈ rs) {x : G} (key : r.tag = h.code x)
    {b j : ℕ} (hj : j < 2^b) (a : ℕ) (y : G) :
    (move a (inflate f.prod b r).lanes).testBit (f.prod*j+h.code y) =
      a.testBit (f.prod*j+h.code (y-x)) := by
  obtain ⟨_,pr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr (h.finite y)))
  have e := beq_iff_eq.mp (List.all_eq_true.mp pr r hr)
  apply Bool.eq_iff_iff.mpr
  unfold inflate
  rw [parallel_move hj (h.finite y),e,key,h.sub]
  simp

#print axioms top_bit
#print axioms below
#print axioms above
#print axioms offset
#print axioms spread_bit
#print axioms parallel_move
#print axioms parallel_shift

end Arxiv.«2612.03591».Exhaust.Packed
