/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RateQuote
public import KeepFixed

/-!
# Rounding lower bounds for sets with a specified number of involutions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Schedules

open Finset Support Moment Growth Threshold Tariffs Rates

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {C A : Finset G} {m c s v i k b n u d j B N : ℕ} {f : Book} {Y : ℕ → ℕ}


def PriorAt (i m : ℕ) (Y : ℕ → ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (C : Finset G),
    C.card < m → IsZeroSumFree C → (involutions C).card = i →
      Y C.card ≤ (sums C id).card

def raiseTo (i k : ℕ) : ℕ := roundup k (2^i)*2^i

def floorAt (Y : ℕ → ℕ) (m i c : ℕ) : ℕ :=
  raiseTo i (max (if c = m then proposed c else Y c) (2^i*(c-i+1)))

theorem raise_to (le : k ≤ d) (div : 2^i ∣ d) : raiseTo i k ≤ d := by
  obtain ⟨a,rfl⟩ := div
  rw [Nat.mul_comm] at le
  rw [Nat.mul_comm (2^i) a]
  exact Nat.mul_le_mul_right _ ((roundup_iff (by positivity : 0 < 2^i)).mpr le)

theorem lower_support (prior : PriorAt i m Y) (le : C.card ≤ m) (hi : m < 147)
    (ha : IsZeroSumFree C) (iv : (involutions C).card = i) :
    floorAt Y m i C.card ≤ (sums C id).card := by
  have div := support_divides ha
  have budget := involution_budget ha
  rw [iv] at div budget
  apply raise_to _ div
  refine max_le ?_ budget
  split
  · exact proposed_prior G C (by omega) ha
  exact prior G C (by omega) ha iv

omit [Fintype G] in
theorem rounded_loss {x : G} (ha : IsZeroSumFree C) (iv : (involutions C).card = i)
    (keep : (involutions (C.erase x)).card = (involutions C).card)
    (loss : d+(sums (C.erase x) id).card = (sums C id).card) :
    2^i ∣ d := by
  have small : IsZeroSumFree (C.erase x) := fun _ h => ha _ (h.trans (erase_subset _ _))
  have h := support_divides ha
  have g := support_divides small
  rw [iv,← loss] at h
  rw [keep,iv] at g
  exact (Nat.dvd_add_left g).mp h

#print axioms raise_to
#print axioms lower_support
#print axioms rounded_loss

end Arxiv.«2612.03591».Schedules
