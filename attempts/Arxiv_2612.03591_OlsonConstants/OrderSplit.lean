/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FollowPath

/-!
# Branching on the ambient order after rounding the support budget
-/

@[expose] public section

namespace Arxiv.«2612.03591».Schedules

open Finset Support Moment Growth Threshold Tariffs Rates

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {C A : Finset G} {m c s v i k b n u d j B N : ℕ} {f : Book} {Y : ℕ → ℕ}


abbrev Paths := List (ℕ × List ℕ)

def crop (i B : ℕ) := B/2^i*2^i

def initialRoom (m B : ℕ) := if m < 96 then m*m-2*B else 16*m+1

def runs (f : Book) (Y : ℕ → ℕ) (m i : ℕ) : ℕ → Paths → Bool
  | _,[] => false
  | B,(N,js)::tail =>
    let t := crop i B
    path f Y m i t N m 0 (initialRoom m t) js &&
      (decide (N = 0) || runs f Y m i (N-1) tail)

theorem crop_upper (div : 2^i ∣ v) (le : v ≤ B) : v ≤ crop i B := by
  calc
    v = v/2^i*2^i := (Nat.div_mul_cancel div).symm
    _ ≤ crop i B := Nat.mul_le_mul_right _ (Nat.div_le_div_right le)

variable {ps : Paths}

theorem run_cases (prefixProof : Prefix 63) (valid : ValidBook f)
    (ha : IsZeroSumFree A) (hm : A.card = m) (hi : m < 147)
    (prior : PriorAt i m Y) (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (iv : (involutions A).card = i) (rem : (sums A id).card ≤ B)
    (neg : 96 ≤ A.card → ¬ Estimate A)
    (test : runs f Y m i B ps = true) : False := by
  induction ps generalizing B with
  | nil => simp [runs] at test
  | cons x tail ih =>
    obtain ⟨N,js⟩ := x
    rw [runs] at test
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
    have order := card_le_univ (sums A id)
    by_cases large : N ≤ Fintype.card G
    · have div := support_divides ha
      rw [iv] at div
      have lim := crop_upper div rem
      have block : Unfinished (initialRoom m (crop i B)) A := by
        refine ⟨neg,fun low => ?_⟩
        rw [initialRoom,ite_eq_left (by omega : m < 96),hm]
        omega
      refine follow_path (js := js) (N := N) (u := 0) (B := crop i B) prefixProof valid ha hm hi
        prior large (room_self _ _) block gen iv (by omega) (by omega) ?_
      rw [hm]
      exact test.1
    exact ih (B := N-1) (by omega) (test.2.resolve_left (by omega))

#print axioms crop_upper
#print axioms run_cases

end Arxiv.«2612.03591».Schedules
