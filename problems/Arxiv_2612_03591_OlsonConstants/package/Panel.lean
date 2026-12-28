/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Spread

/-!
# Combining the states with and without a new position
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

def combine (n b a z : ℕ) :=
  (a &&& tops (n*(1 <<< b))) ||| (z <<< (n*(1 <<< b)))

theorem lower_half {n j y b : ℕ} (hy : y < n) (hj : j < 2^b) (a z : ℕ) :
    (combine n b a z).testBit (n*j+y) = a.testBit (n*j+y) := by
  have hl := below hy hj
  simp [combine,Nat.one_shiftLeft,top_bit,hl,not_le.mpr hl]

theorem upper_half {n j b : ℕ} (y a z : ℕ) :
    (combine n b a z).testBit (n*(j+2^b)+y) = z.testBit (n*j+y) := by
  have le : n*2^b ≤ n*(j+2^b)+y := above (by omega)
  have e : n*(j+2^b)+y - n*2^b = n*j+y := by rw [mul_add];omega
  simp [combine,Nat.one_shiftLeft,top_bit,le,not_lt.mpr le,e]

def levels (n : ℕ) : ℕ → ℕ → ℕ
  | 0,r => if r == 0 then tops n else 0
  | j+1,r =>
      levels n j r ||| (if r == 0 then 0 else levels n j (r-1) <<< (n * (1 <<< j)))

def initial (n : ℕ) : List Row → ℕ × ℕ
  | [] => (1,1)
  | r::rs =>
    let (a,u) := initial n rs
    let steps := (inflate n rs.length r).lanes
    let b := move a steps
    let v := move u steps
    (combine n rs.length a (a ||| b),combine n rs.length u ((u ||| v) &&& (a ^^^ b)))

def AtLevel (n b j t : ℕ) : Prop :=
  ∀ y < n, (levels n b t).testBit (n*j+y) = true

theorem level_skip {n b j t : ℕ} (l : AtLevel n b j t) :
    AtLevel n (b+1) j t := by
  intro y hy
  rw [levels,Nat.testBit_or,l y hy,Bool.true_or]

theorem level_take {n b j t : ℕ} (l : AtLevel n b j t) :
    AtLevel n (b+1) (j+2^b) (t+1) := by
  intro y hy
  have le : n*2^b ≤ n*(j+2^b)+y := above (by omega)
  have e : n*(j+2^b)+y - n*2^b = n*j+y := by rw [mul_add];omega
  simp [levels,Nat.one_shiftLeft,le,e,l y hy]

variable {f : List ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G] (h : Labels f G)

def Slot (j : ℕ) (w : G → G) (P : Finset G) (a u : ℕ) : Prop :=
  ∀ y : G, ((a.testBit (f.prod*j+h.code y) = true) ↔ 0 < (reps P w y).card) ∧
    ((u.testBit (f.prod*j+h.code y) = true) ↔ (reps P w y).card = 1)

variable {w : G → G} {P : Finset G} {a u b j : ℕ}

theorem slot_add {rows : List Row} (ok : valid f rows = true)
    {r : Row} (hr : r ∈ rows) {x : G} (key : r.tag = h.code (w x))
    (fresh : x ∉ P) (hj : j < 2^b) (old : Slot h j w P a u) :
    Slot h j w (insert x P) (a ||| move a (inflate f.prod b r).lanes)
      ((u ||| move u (inflate f.prod b r).lanes) &&&
        (a ^^^ move a (inflate f.prod b r).lanes)) := by
  intro y
  have ⟨s₁,u₁⟩ := old y
  have ⟨s₂,u₂⟩ := old (y-w x)
  simp only [reps_insert fresh,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
    parallel_shift h ok hr key hj,Bool.and_eq_true,Bool.or_eq_true,s₁,s₂,u₁,u₂]
  grind

def Ready (j : ℕ) (w : G → G) (P : Finset G) (rs : List Row) : Prop :=
  Slot h j w P (initial f.prod rs).1 (initial f.prod rs).2

theorem slot_skip {rs : List Row} (r : Row) (hj : j < 2^rs.length) (old : Ready h j w P rs) :
    Ready h j w P (r::rs) := by
  intro y
  simp only [initial,lower_half (h.finite y) hj]
  exact old y

theorem slot_take {rows : List Row} (ok : valid f rows = true)
    {r : Row} (hr : r ∈ rows) {x : G} (key : r.tag = h.code (w x))
    {rs : List Row} (fresh : x ∉ P) (hj : j < 2^rs.length) (old : Ready h j w P rs) :
    Ready h (j+2^rs.length) w (insert x P) (r::rs) := by
  intro y
  simp only [initial,upper_half]
  exact slot_add h ok hr key fresh hj old y

#print axioms lower_half
#print axioms upper_half
#print axioms level_skip
#print axioms level_take
#print axioms slot_add
#print axioms slot_skip
#print axioms slot_take

end Arxiv.«2612.03591».Exhaust.Packed
