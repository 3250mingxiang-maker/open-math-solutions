/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Renumber

/-!
# Counting the set bits in every byte by three pairwise additions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

def repeated (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => d+256*repeated d n

def pairedBits (d t a : ℕ) : ℕ := (a &&& d)+((a >>> t) &&& d)

def counters (n a : ℕ) : ℕ :=
  let x := pairedBits (repeated 85 n) 1 a
  let y := pairedBits (repeated 51 n) 2 x
  pairedBits (repeated 15 n) 4 y

variable {d t : ℕ}

theorem shifted_low (a : ℕ) (hd : d < 2^(8-t)) (ht : t ≤ 8) :
    ((a % 256) >>> t) &&& d = (a >>> t) &&& d := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8-t
  · have small : t+i < 8 := by omega
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    rw [show 256 = 2^8 from rfl,Nat.testBit_mod_two_pow]
    simp [small]
  · have off := Nat.testBit_eq_false_of_lt (hd.trans_le (Nat.pow_le_pow_right
      (show 0 < 2 by decide) (not_lt.mp hi)))
    simp [Nat.testBit_and,off]

theorem mask_step (D a : ℕ) (hd : d < 256) :
    a &&& (d+256*D) = (a &&& d)+256*((a >>> 8) &&& D) := by
  have low : (a &&& (d+256*D)) % 256 = (a &&& d) := by
    have e (x y : ℕ) : (x &&& y) % 256 = x % 256 &&& (y % 256) :=
      Nat.and_mod_two_pow (n := 8)
    have low : a &&& d < 256 := lt_of_le_of_lt Nat.and_le_right hd
    rw [e,show (d+256*D) % 256 = d by omega]
    have h := e a d
    rwa [Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt low,eq_comm] at h
  have hi : (a &&& (d+256*D))/256 = (a >>> 8) &&& D := by
    rw [show 256 = 2^8 from rfl,← Nat.shiftRight_eq_div_pow,show 2^8 = 256 from rfl]
    have eq : (d+256*D) >>> 8 = D := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
    rw [Nat.shiftRight_and_distrib,eq]
  rw [← low,← hi,Nat.mod_add_div]

theorem pair_step (D a : ℕ) (hd : d < 2^(8-t)) (ht : t ≤ 8) :
    pairedBits (d+256*D) t a =
      pairedBits d t (a % 256)+256*pairedBits D t (a >>> 8) := by
  have lt : d < 256 := hd.trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 8-t ≤ 8 by omega))
  have eq : (a % 256) &&& d = a &&& d := by
    simpa using shifted_low (d := d) (t := 0) a lt (by decide)
  unfold pairedBits
  rw [mask_step D a lt,mask_step D (a >>> t) lt,eq,shifted_low a hd ht,
    ← Nat.shiftRight_add,← Nat.shiftRight_add,add_comm t]
  omega

theorem pair_small (a : ℕ) (hd : d < 128) : pairedBits d t a < 256 := by
  unfold pairedBits
  have l : a &&& d ≤ d := Nat.and_le_right
  have r : (a >>> t) &&& d ≤ d := Nat.and_le_right
  omega

theorem counters_step (n a : ℕ) :
    counters (n+1) a = counters 1 (a % 256)+256*counters n (a >>> 8) := by
  have shift (x y : ℕ) (h : x < 256) : (x+256*y) >>> 8 = y := by
    rw [Nat.shiftRight_eq_div_pow]
    change (x+256*y)/256 = y
    omega
  have mod' (x y : ℕ) (h : x < 256) : (x+256*y) % 256 = x := by omega
  have l (x : ℕ) := pair_small (d := 85) (t := 1) x (by decide)
  have u (x : ℕ) := pair_small (d := 51) (t := 2) x (by decide)
  unfold counters
  dsimp only
  have rep (d : ℕ) : repeated d (n+1) = d+256*repeated d n := rfl
  rw [rep 15,rep 51,rep 85]
  rw [pair_step (repeated 85 n) a (by decide) (by decide),
    pair_step (repeated 51 n) _ (by decide) (by decide),
    pair_step (repeated 15 n) _ (by decide) (by decide)]
  simp only [mod' _ _ (l _),shift _ _ (l _),mod' _ _ (u _),shift _ _ (u _)]
  rfl

#print axioms shifted_low
#print axioms mask_step
#print axioms pair_step
#print axioms pair_small
#print axioms counters_step

end Arxiv.«2612.03591».Exhaust.Orbit
