/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Saturated

/-!
# The sharp profile under the saturated endpoint conditions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : Finset G} {q : ℕ} [NeZero q] {p : G →+ ZMod q} {f : G → G × ℤ}

def OddEstimate (G : Type*) [AddCommGroup G] [Fintype G] (m : ℕ) : Prop :=
  Odd (Fintype.card G) → m*(m+1)/2 ≤ Fintype.card G+1 ∨
    IsAddCyclic G ∧ ∃ s : ℕ, 1 ≤ s ∧ m = 5*s+2 ∧ 2*Fintype.card G = 25*s*(s+1)

def Estimate (A : Finset G) : Prop :=
  A.card*A.card/2+2 ≤ (sums A id).card ∧ OddEstimate G A.card

def Critical (A : Finset G) : Prop :=
  (sums A id).card ≤ A.card*A.card/2+1 ∨
    Odd (Fintype.card G) ∧ 2*Fintype.card G+4 ≤ A.card*(A.card+1)

theorem outside (h : ¬ Critical A) : Estimate A := by
  unfold Critical at h
  push Not at h
  exact ⟨by omega,fun odd => Or.inl (by have := h.2 odd; omega)⟩

theorem budget (hm : 20 ≤ A.card) (h : Critical A) :
    2*(sums A id).card ≤ A.card*(A.card+1) := by
  rcases h with low|⟨_,low⟩
  · have h' : 2*(sums A id).card ≤ A.card*A.card+2 := by omega
    nlinarith
  · have := card_le_univ (sums A id)
    omega

theorem settled (onto : Function.Surjective p)
    (ha : IsZeroSumFree A) (align : Oriented A p f) (sat : Saturated p A f)
    (hm : 20 ≤ A.card) : Estimate A := by
  obtain ⟨cost,ends⟩ := end_facts onto ha align sat
  refine ⟨terminal_support hm sat.1 cost ends,fun odd => ?_⟩
  by_cases small : 2*Fintype.card G+4 ≤ A.card*(A.card+1)
  · have h := Lift.quotient_size p onto
    have low := small
    rw [h] at low odd
    obtain ⟨five,top⟩ := terminal_odd sat.1 odd cost ends low
    exact Or.inr (exceptional_end onto ha align sat hm five top small)
  left
  omega

#print axioms outside
#print axioms budget
#print axioms settled

end Arxiv.«2612.03591».Threshold
