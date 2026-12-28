/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TrialCurve

/-!
# Justifying the small-subgroup and ordinary deletion entries
-/

@[expose] public section

namespace Arxiv.«2612.03591».Tariffs

open Finset Support Moment Growth

variable {m c i u b : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C : Finset G}

theorem budget_cut (hi : i ≤ m) (bad : 2^i*(m-i+1) < b)
    (cap : b ≤ 2^(c+1)*(m-c)) : i ≤ c := by
  by_contra! gt
  have low := Fifth.inv_mono (c+1) i m gt hi
  rw [show m-(c+1)+1=m-c by omega] at low
  omega

theorem limit_slots (prior : Prior.{0} proposed m)
    (hf : IsZeroSumFree C) (hc : C.card ≤ m)
    (test : slotTest C.card = true)
    (H : Finset G) (hz : 0 ∈ H) (hs : Subclosed H) (lt : H.card < C.card) :
    (C ∩ H).card ≤ capacityAt C.card := by
  by_contra! high
  let L := subgroup H hz hs
  let : Fintype L := Fintype.ofFinite L
  have size : Fintype.card L = H.card := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_coe_finset H
  obtain ⟨D,sub,count⟩ := exists_subset_card_eq high
  have inside : (D : Set G) ⊆ L := fun _ hx => (mem_inter.mp (sub hx)).2
  have free : IsZeroSumFree D := fun _ h => hf _ (h.trans (sub.trans inter_subset_left))
  obtain ⟨B,eq,hb,_,_⟩ := restrict_to L inside free
  obtain ⟨half,_,short⟩ := Threshold.kernel_size hb
  have num := card_le_univ (sums B id)
  have lo := (prior L B (by omega) hb).trans num
  change D.card = capacityAt C.card + 1 at count
  rw [eq,count] at half short lo
  simp only [slotTest,decide_eq_true_eq] at test
  omega

theorem pay_given (prior : Prior.{0} proposed m)
    (hf : IsZeroSumFree C) (low : 2 ≤ C.card) (high : C.card ≤ m)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (inv : (involutions C).card ≤ i)
    (slots : slotTest C.card = true) (pos : 0 < b)
    (left : b+2 ≤ (sums C id).card) (right : b+(sums C id).card ≤ Fintype.card G+2) :
    ∃ g ∈ C, tariff C.card i b + (sums (C.erase g) id).card ≤ (sums C id).card := by
  obtain ⟨g,mem,loss⟩ := guaranteed_deletion hf low gen inv
    (limit_slots prior hf high slots) pos left right
  have pv : 0 < Growth.slope (width C i) (capacityAt C.card) := by unfold Growth.slope width; omega
  exact ⟨g,mem,(Nat.add_le_add_right (charge_required (x := width C i) pos pv) _).trans loss⟩

theorem pay_trial (prior : Prior.{0} proposed m)
    (hf : IsZeroSumFree C) (low : 2 ≤ C.card) (high : C.card ≤ m)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (inv : (involutions C).card ≤ i)
    (slots : slotTest C.card = true) (start : C.card = m → u = 0)
    (rem : u+(sums C id).card ≤ Fintype.card G) :
    ∃ g ∈ C, tariff C.card i (lowerSide C.card u) + (sums (C.erase g) id).card ≤
      (sums C id).card := by
  have big := Fifth.pair_linear hf low
  have left : lowerSide C.card u + 2 ≤ (sums C id).card := by
    unfold lowerSide
    by_cases lt : C.card < m
    · have prev := prior G C lt hf
      omega
    rw [start (by omega)]
    omega
  exact pay_given prior hf low high gen inv slots
    (by unfold lowerSide; omega) left (by unfold lowerSide; omega)

#print axioms budget_cut
#print axioms limit_slots
#print axioms pay_given
#print axioms pay_trial

end Arxiv.«2612.03591».Tariffs
