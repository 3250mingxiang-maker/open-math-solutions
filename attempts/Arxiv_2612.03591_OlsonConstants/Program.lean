/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import OrderSplit
public import KeepOrder

/-!
# Induction from a family of checked paths to a sharp estimate
-/

@[expose] public section

namespace Arxiv.«2612.03591».Schedules

open Finset Support Moment Growth Threshold Tariffs Rates

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {C A : Finset G} {m c s v i k b n u d j B N : ℕ} {f : Book} {Y : ℕ → ℕ}


abbrev Plan := ℕ → Paths

def budget (Y : ℕ → ℕ) (i m : ℕ) : ℕ :=
  if m < 96 then Y m-1 else if i = 0 then m*(m+1)/2-2 else m*m/2+1

def row (f : Book) (Y : ℕ → ℕ) (P : Plan) (i m : ℕ) : Bool :=
  if m < 26 then decide (Y m ≤ proposed m)
  else decide (m < 96 ∨ Y m ≤ m*m/2+2) && runs f Y m i (budget Y i m) (P m)

def Certified (f : Book) (Y : ℕ → ℕ) (P : Plan) (i : ℕ) : Prop :=
  ∀ m < 147, row f Y P i m = true

theorem zero_fixed (ha : IsZeroSumFree A) (odd : Odd (Fintype.card G)) :
    (involutions A).card = 0 := by
  by_contra! pos
  have h : 2 ∣ Fintype.card G :=
    dvd_trans (dvd_pow_self 2 pos) (involutions_in_order ha)
  obtain ⟨k,hk⟩ := odd
  omega

theorem critical_budget (Y : ℕ → ℕ)
    (ha : IsZeroSumFree A) (low : 96 ≤ A.card) (crit : Critical A)
    (iv : (involutions A).card = i) :
    (sums A id).card ≤ budget Y i A.card := by
  rw [budget,ite_eq_right (by omega : ¬ A.card < 96)]
  have order := card_le_univ (sums A id)
  rcases crit with base|⟨odd,bad⟩
  · split
    · rw [Nat.mul_succ]
      omega
    exact base
  have ie := zero_fixed ha odd
  rw [ite_eq_left (by omega : i = 0)]
  omega

variable {P : Plan}

theorem estimate_row (prefixProof : Prefix 63) (valid : ValidBook f)
    (ha : IsZeroSumFree A) (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (iv : (involutions A).card = i) (low : 96 ≤ A.card) (hi : A.card < 147)
    (prior : PriorAt i A.card Y) (test : row f Y P i A.card = true) :
    Estimate A := by
  rw [row,ite_eq_right (by omega : ¬ A.card < 26),Bool.and_eq_true] at test
  by_contra bad
  have crit : Critical A := by
    by_contra fail
    exact bad (outside fail)
  exact run_cases prefixProof valid ha rfl hi prior gen iv
    (critical_budget Y ha low crit iv) (fun _ => bad) test.2

theorem support_row (prefixProof : Prefix 63) (valid : ValidBook f)
    (ha : IsZeroSumFree A) (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (iv : (involutions A).card = i) (hi : A.card < 147)
    (prior : PriorAt i A.card Y) (test : row f Y P i A.card = true) :
    Y A.card ≤ (sums A id).card := by
  by_cases small : A.card < 26
  · rw [row,ite_eq_left small,decide_eq_true_eq] at test
    exact test.trans (proposed_prior G A (by omega) ha)
  by_cases low : 96 ≤ A.card
  · have le := (estimate_row prefixProof valid ha gen iv low hi prior test).1
    rw [row,ite_eq_right small,Bool.and_eq_true,decide_eq_true_eq] at test
    omega
  rw [row,ite_eq_right small,Bool.and_eq_true] at test
  by_contra! bad
  exact run_cases (B := budget Y i A.card) prefixProof valid ha rfl hi prior gen iv
    (by rw [budget,ite_eq_left (by omega : A.card < 96)]; omega)
    (fun h => False.elim (low h)) test.2

theorem support_schedule (prefixProof : Prefix 63) (valid : ValidBook f)
    (test : Certified f Y P i) : PriorAt i 147 Y := by
  suffices all : ∀ m : ℕ, m < 147 → ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (C : Finset G), C.card = m → IsZeroSumFree C → (involutions C).card = i →
      Y C.card ≤ (sums C id).card from
    fun G _ _ _ C hi => all C.card hi G C rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hi G _ _ _ C card hf iv
    let L := AddSubgroup.closure (C : Set G)
    let : Fintype L := Fintype.ofFinite L
    obtain ⟨D,eq,hd,keep,num,gen⟩ := restrict_fixed L AddSubgroup.subset_closure hf
    have prior : PriorAt i D.card Y :=
      fun E _ _ _ Z lt => ih Z.card (by omega) (by omega) E Z rfl
    have h := support_row prefixProof valid hd (gen le_rfl) (keep.trans iv)
      (by omega) prior (test D.card (by omega))
    rw [eq] at h
    exact h.trans num

#print axioms zero_fixed
#print axioms critical_budget
#print axioms estimate_row
#print axioms support_row
#print axioms support_schedule

end Arxiv.«2612.03591».Schedules
