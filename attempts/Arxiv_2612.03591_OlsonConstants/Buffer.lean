/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SmallValues
public import AllSeeds
public import Progressions

/-!
# A quadratic support bound with an absolute error term
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Bounds

/-- The second branch is only needed below the explicit threshold. -/
def Buffered (d m w : ℕ) : Prop :=
  m*m/2+2 ≤ w ∨ 505*m*m ≤ 1000*w+d

def Start (d : ℕ) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] (A : Finset E),
    A.card < 1000 → IsZeroSumFree A → Buffered d A.card (sums A id).card

variable {m t k w d : ℕ}

theorem buffer_gap (b : Buffered d k w) (lt : k < m)
    (lo : 2*t ≤ m*(m+1)) (bias : 1000*t+d ≤ 505*m*m+500*m) :
    1000*t+505*k*k ≤ 505*m*m+500*m+1000*w := by
  rcases b with small|large
  · have h : k*k ≤ 2*w := by omega
    nlinarith [Nat.mul_le_mul lt.le lt.le]
  omega

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}

theorem estimate_if_near (ha : IsZeroSumFree A) (hm : 1000 ≤ A.card)
    (bias : 1000*(sums A id).card+d ≤ 505*A.card*A.card+500*A.card)
    (prior : ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] (B : Finset E),
      B.card < A.card → IsZeroSumFree B → Buffered d B.card (sums B id).card) :
    Estimate A := by
  by_cases crit : Critical A
  case neg => exact outside crit
  refine induction_step Lift.all_progressions all_seeds all_endpoints ?_ ha hm
  intro E _ _ _
  refine ⟨fun _ => Fifth.support_fifth,fun B _ lt hb => ?_⟩
  exact buffer_gap (prior E B lt hb) lt (budget (by omega) crit) bias

theorem buffered_support (start : Start d) (ha : IsZeroSumFree A) :
    Buffered d A.card (sums A id).card := by
  suffices ∀ u : ℕ, ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E]
      (B : Finset E), B.card = u → IsZeroSumFree B → Buffered d B.card (sums B id).card from
    this A.card G A rfl ha
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro E _ _ _ B he hb
    by_cases small : B.card < 1000
    · exact start E B small hb
    by_cases bound : 505*B.card*B.card ≤ 1000*(sums B id).card+d
    · exact .inr bound
    refine .inl (estimate_if_near (d := d) hb (by omega) (by omega) ?_).1
    intro F _ _ _ C hC
    exact ih C.card (by omega) F C rfl

theorem after_buffer (start : Start d) (ha : IsZeroSumFree A)
    (hm : 1000 ≤ A.card) (hd : d ≤ 5*A.card*A.card) : Estimate A := by
  by_cases crit : Critical A
  case neg => exact outside crit
  have h := budget (by omega) crit
  refine estimate_if_near (d := d) ha hm (by nlinarith) ?_
  exact fun _ _ _ _ _ _ hf => buffered_support start hf

theorem fifth_start : Start 304390305 := by
  intro E _ _ _ B h hb
  right
  have hi : B.card ≤ 999 := by omega
  nlinarith [Fifth.support_fifth hb,Nat.mul_le_mul hi hi]

#print axioms buffer_gap
#print axioms estimate_if_near
#print axioms buffered_support
#print axioms after_buffer
#print axioms fifth_start

end Arxiv.«2612.03591».Threshold
