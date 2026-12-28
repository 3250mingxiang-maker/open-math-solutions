/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Border

/-!
# Passing from generating sets to all groups and from sizes to orders
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def FromSize (s : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
    s ≤ A.card → IsZeroSumFree A → Estimate A

variable {s n : ℕ}

theorem from_generation (hs : 1 ≤ s)
    (ready : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
      s ≤ A.card → IsZeroSumFree A → AddSubgroup.closure (A : Set G) = ⊤ → Estimate A) :
    FromSize s := by
  intro G _ _ _ A hm ha
  by_cases gen : AddSubgroup.closure (A : Set G) = ⊤
  · exact ready G A hm ha gen
  let L := AddSubgroup.closure (A : Set G)
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨B,he,hb,hM,hgen⟩ := restrict_to L AddSubgroup.subset_closure ha
  have res := (ready L B (by omega) hb (hgen le_rfl)).1.trans hM
  rw [he] at res
  have hn := proper_order gen
  have high : A.card*A.card ≤ Fintype.card G := by omega
  exact ⟨res, fun _ => .inl (by
    have h : A.card*(A.card+1) ≤ 2*Fintype.card G := by
      nlinarith [Nat.mul_le_mul_right A.card (hs.trans hm)]
    omega)⟩

theorem size_cut (ready : FromSize s) (hs : 96 ≤ s)
    (hn : (s-1)*s ≤ 2*n+2) : Above n := by
  intro E _ _ _ B he hb
  classical
  by_cases le : s ≤ B.card
  · have h := ready E B le hb
    exact ⟨h.1.trans (card_le_univ _),h.2⟩
  have k : B.card ≤ s-1 := by omega
  have k' : B.card+1 ≤ s := by omega
  have ht := Nat.mul_le_mul k k'
  have hl := Nat.mul_le_mul k k
  have h : (s-1)*(s-1)+(s-1) = (s-1)*s := by
    conv => rhs; rhs; rw [← Nat.sub_add_cancel (show 1 ≤ s by omega)]
    rw [mul_add,mul_one]
  exact ⟨by omega,fun _ => .inl (by omega)⟩

#print axioms from_generation
#print axioms size_cut

end Arxiv.«2612.03591».Threshold
