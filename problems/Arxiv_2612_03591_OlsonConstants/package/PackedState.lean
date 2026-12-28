/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ReadFrame

/-!
# Meaning of a block reached by a zero-sum free set
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}

structure Represents (P : Finset G) (t z : ℕ) : Prop where
  sums : ∀ y : G, (z.testBit (h.code y) = true ↔
    0 < (reps P (representative h) y).card)
  unique : ∀ y : G, (z.testBit (128+h.code y) = true ↔
    (reps P (representative h) y).card = 1)
  left : field 256 7 z = 3*t

theorem via_bits (size : f.prod ≤ 128) (rep : Represents h P t z)
    (same : ∀ i < 263, y.testBit i = z.testBit i) : Represents h P t y := by
  refine ⟨fun v => ?_,fun v => ?_,?_⟩
  · rw [same (h.code v) ((h.finite v).trans_le (size.trans (by decide)))]
    exact rep.sums v
  · have := h.finite v
    rw [same (128+h.code v) (by omega)]
    exact rep.unique v
  rw [← rep.left]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [field_bit,field_bit]
  by_cases hi : i < 7
  · rw [same (256+i) (by omega)]
  simp [hi]

theorem state_nonzero (sub : P ⊆ A) (free : IsZeroSumFree A) (rep : Represents h P t z) :
    z ≠ 0 := by
  obtain ⟨y,hy⟩ := rep_unique h free P sub
  have inside := (rep.unique y).mpr hy
  intro empty
  simp [empty] at inside

theorem unique_ne (size : f.prod ≤ 128) (sub : P ⊆ A) (free : IsZeroSumFree A)
    (rep : Represents h P t z) : field 128 128 z ≠ 0 := by
  obtain ⟨y,hy⟩ := rep_unique h free P sub
  intro emp
  have lt := (h.finite y).trans_le size
  have ht : (field 128 128 z).testBit (h.code y) = true := by
    rw [field_bit,(rep.unique y).mpr hy,decide_eq_true lt]; rfl
  simp [emp] at ht

theorem capacity128 [Fintype G] (eq : f.prod = Fintype.card G)
    (rep : Represents h P t z) :
    countBits (field 0 f.prod z) 128 ≤ (Support.sums P (representative h)).card := by
  rw [count_sum,sum_boole,Nat.cast_id]
  rw [← card_image_of_injective _ h.injective]
  apply card_le_card
  intro i hi
  obtain ⟨_,hit⟩ := mem_filter.mp hi
  rw [field_bit,zero_add,Bool.and_eq_true,decide_eq_true_eq] at hit
  have mem := mem_range.mpr hit.2
  rw [← full_labels h eq] at mem
  obtain ⟨v,_,rfl⟩ := mem_image.mp mem
  exact mem_image.mpr ⟨v,(sums_iff_card_pos _ _ _).mpr ((rep.sums v).mp hit.1),rfl⟩

#print axioms via_bits
#print axioms state_nonzero
#print axioms unique_ne
#print axioms capacity128

end Arxiv.«2612.03591».Exhaust.Batch
