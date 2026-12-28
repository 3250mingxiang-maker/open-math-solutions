/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Ambient
public import Transfer
public import Reduction

/-!
# Joining the finite and large-order arguments

The orders through seven need no external calculation. At intermediate
orders an exclusion for a cyclic group need only settle the square
inequality. The three further inputs below are mathematical statements
which still require the paper and the external computations.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Finset Support Growth

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem cyclic_comparison (cyc : IsAddCyclic G) :
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  have iso : Nonempty (G ≃+ ZMod (Nat.card G)) := ⟨(zmodAddCyclicAddEquiv cyc).symm⟩
  rw [Nat.card_eq_fintype_card] at iso
  let e := Classical.choice iso
  let : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  refine Nat.sInf_le fun A he ha => ?_
  have h := lt_olsonConstant_of_isZeroSumFree (free_transport e ha)
  rw [card_image_of_injective _ e.injective] at h
  exact h.ne he

theorem erdos_of_square
    (h : ∀ A : Finset G, IsZeroSumFree A → A.card*A.card < 2*Fintype.card G)
    (A : Finset G) (ht : Real.sqrt (2 * Fintype.card G) ≤ A.card) : ¬ IsZeroSumFree A := by
  intro hf
  have hr := (Real.sqrt_le_iff.mp ht).2
  rw [sq] at hr
  exact (h A hf).not_ge (by exact_mod_cast hr)

theorem both_through_seven (hn : Fintype.card G ≤ 7) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  classical
  have small (A : Finset G) (hf : IsZeroSumFree A) : A.card ≤ Fintype.card G/2 := by
    have := half_order hf
    omega
  by_cases e : Fintype.card G = 6
  · have hs (A : Finset G) (hf : IsZeroSumFree A) : A.card*A.card < 2*Fintype.card G := by
      have h : A.card ≤ 3 := by have := small A hf; omega
      have := Nat.mul_le_mul h h
      omega
    exact ⟨erdos_of_square hs,subocz_of_erdos_even (by rw [e]; decide) (erdos_of_square hs)⟩
  · refine both_of_triangle ?_ small
    have h := Fintype.card_pos (α := G)
    interval_cases Fintype.card G <;> first | decide | contradiction

def ExcludedAt (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∃ k : ℕ, k*k < 2*Fintype.card G ∧ (IsAddCyclic G ∨ CoveredSize (Fintype.card G) k) ∧
    (∀ A : Finset G, A.card = k+1 → ¬ IsZeroSumFree A)

theorem both_of_exclusion (hn : 7 ≤ Fintype.card G) (h : ExcludedAt G) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  obtain ⟨k,hs,cyc|hc,ex⟩ := h
  · refine ⟨erdos_of_square ?_,cyclic_comparison cyc⟩
    intro A hf
    have ha := lt_olsonConstant_of_isZeroSumFree hf
    have ho : olsonConstant G ≤ k+1 := Nat.sInf_le ex
    have hm : A.card ≤ k := by omega
    exact (Nat.mul_le_mul hm hm).trans_lt hs
  · exact both_of_search_exclusion hn hc ex

/-- The large-order paper inputs separate the ordinary support bound
from the additional information for odd ambient order. -/
def AsymptoticInput (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ A : Finset G, 96 ≤ A.card → IsZeroSumFree A →
    A.card*A.card/2+2 ≤ Fintype.card G ∧
    (Odd (Fintype.card G) → A.card*(A.card+1)/2 ≤ Fintype.card G+1 ∨
      ∃ s : ℕ, 1 ≤ s ∧ A.card = 5*s+2 ∧ 2*Fintype.card G = 25*s*(s+1))

theorem both_of_asymptotic (hn : 4558 ≤ Fintype.card G) (h : AsymptoticInput G) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  apply both_of_large_profile hn
  intro A ha hf
  obtain ⟨hs,ho⟩ := h A ha hf
  rcases Nat.even_or_odd (Fintype.card G) with e|o
  · exact .inl ⟨e,by omega⟩
  rcases ho o with l|r
  · exact .inr (.inl (by omega))
  · exact .inr (.inr r)

/-- Both exact target types with the remaining inputs displayed. -/
theorem conditional_targets
    (small : ∀ (G : Type) [AddCommGroup G] [Fintype G],
      8 ≤ Fintype.card G → Fintype.card G ≤ 320 → ExcludedAt G)
    (middle : ∀ (G : Type) [AddCommGroup G] [Fintype G],
      321 ≤ Fintype.card G → Fintype.card G ≤ 4557 → ExcludedAt G)
    (large : ∀ (G : Type) [AddCommGroup G] [Fintype G],
      4558 ≤ Fintype.card G → AsymptoticInput G) :
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G],
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G))) := by
  have point (G : Type) [AddCommGroup G] [Fintype G] :
      (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
    by_cases a : Fintype.card G ≤ 7
    · exact both_through_seven a
    by_cases b : Fintype.card G ≤ 320
    · exact both_of_exclusion (by omega) (small G (by omega) b)
    by_cases c : Fintype.card G ≤ 4557
    · exact both_of_exclusion (by omega) (middle G (by omega) c)
    exact both_of_asymptotic (by omega) (large G (by omega))
  exact ⟨fun G _ _ => (point G).1,fun G _ _ => (point G).2⟩

#print axioms cyclic_comparison
#print axioms erdos_of_square
#print axioms both_through_seven
#print axioms both_of_exclusion
#print axioms both_of_asymptotic
#print axioms conditional_targets

end Arxiv.«2612.03591».Bounds
