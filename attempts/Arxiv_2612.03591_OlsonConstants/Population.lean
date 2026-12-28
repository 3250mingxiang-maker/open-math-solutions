/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TileCounter

/-!
# A lower bound on set size from parallel byte counts
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

def countBits (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countBits a n + (if a.testBit n then 1 else 0)

def population (n a : ℕ) : ℕ := counters ((n+7)/8) (a % (1 <<< n)) % 255

theorem count_sum (a m : ℕ) :
    countBits a m = ∑ i ∈ range m, if a.testBit i then 1 else 0 := by
  induction m with
  | zero => simp [countBits]
  | succ n ih => rw [countBits,sum_range_succ,ih]

theorem count_step (a m : ℕ) :
    countBits a (8+m) = countBits (a%256) 8 + countBits (a >>> 8) m := by
  rw [count_sum,count_sum,count_sum,sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [show 256 = 2^8 from rfl,Nat.testBit_mod_two_pow]
    simp [mem_range.mp hi]
  · simp only [Nat.testBit_shiftRight]

theorem small_checks : ∀ a : Fin 256, counters 1 a.val = countBits a.val 8 := by
  decide +kernel

theorem counters_mod (n a : ℕ) :
    counters n a % 255 = countBits a (8*n) % 255 := by
  induction n generalizing a with
  | zero => simp [counters,repeated,pairedBits,countBits]
  | succ n ih =>
    have atByte := small_checks ⟨a%256,Nat.mod_lt _ (by decide)⟩
    change counters 1 (a%256) = countBits (a%256) 8 at atByte
    rw [Nat.mul_succ,add_comm (8*n),count_step,counters_step,atByte]
    have e := ih (a >>> 8)
    omega

theorem population_le (n a : ℕ) :
    population n a ≤ ((range n).filter (fun i => a.testBit i)).card := by
  rw [population,counters_mod]
  refine (Nat.mod_le _ _).trans ?_
  rw [count_sum,sum_boole,Nat.cast_id]
  apply card_le_card
  intro i hi
  rw [mem_filter,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
    decide_eq_true_eq] at hi
  exact mem_filter.mpr ⟨mem_range.mpr hi.2.1,hi.2.2⟩

#print axioms count_sum
#print axioms count_step
#print axioms small_checks
#print axioms counters_mod
#print axioms population_le

end Arxiv.«2612.03591».Exhaust.Orbit
