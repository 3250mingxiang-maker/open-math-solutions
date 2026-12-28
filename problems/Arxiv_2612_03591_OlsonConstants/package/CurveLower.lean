/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Curb
public import TrialRun

/-!
# An unconditional support bound obtained by induction through size 250
-/

@[expose] public section

namespace Arxiv.«2612.03591».Tariffs

open Finset Support Moment Growth

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}
  {m u : ℕ}

theorem all_slots (low : 2 ≤ m) (high : m ≤ 250) : slotTest m = true := by
  have test := trial_ok low (by omega)
  simp only [trial,Bool.and_eq_true] at test
  exact test.1.1

theorem walk_bounds (high : m ≤ 250) (prior : Prior.{0} proposed m) (hf : IsZeroSumFree C)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (cl : 1 ≤ C.card) (cu : C.card ≤ m)
    (inv : (involutions C).card ≤ allowed m) (start : C.card = m → u = 0)
    (rem : u+(sums C id).card ≤ Fintype.card G) (test : walk m (C.card-1) u = true) :
    proposed m ≤ u+(sums C id).card := by
  induction C using Finset.strongInductionOn generalizing u with
  | _ C ih =>
    by_cases low : 2 ≤ C.card
    case neg =>
      have := linear_support hf
      rw [show C.card-1=0 by omega,walk,decide_eq_true_eq] at test
      omega
    obtain ⟨bound,step⟩ := walk_next low test
    obtain ⟨x,hx,loss⟩ := pay_trial prior hf low cu gen inv
      (all_slots low (cu.trans high)) start rem
    have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have he := card_erase_of_mem hx
    by_cases next : AddSubgroup.closure (C.erase x : Set G) = ⊤
    · have hI : involutions (C.erase x) ⊆ involutions C :=
        filter_subset_filter _ (erase_subset _ _)
      have h := ih _ (erase_ssubset hx) hf' next (by omega) (by omega)
        ((card_le_card hI).trans inv) (u := u+tariff C.card (allowed m) (lowerSide C.card u))
        (by omega) (by omega) (by rwa [he])
      omega
    · have hd := proper_halving hx gen next
      have hp := prior G (C.erase x) (by omega) hf'
      rw [he] at hp
      omega

theorem proposed_prior : Prior.{0} proposed 251 := by
  intro E _ _ _ A ha hf
  suffices ∀ m : ℕ, m ≤ 250 → ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      ∀ C : Finset G, C.card = m → IsZeroSumFree C → proposed m ≤ (sums C id).card from
    this A.card (by omega) E A rfl hf
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro high G _ _ _ C size hc
    by_cases low : 2 ≤ m
    case neg =>
      have bound := linear_support hc
      rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
      · change 1 ≤ _
        omega
      · change 2 ≤ _
        omega
    have prior : Prior.{0} proposed m := fun E _ _ _ D hd => ih D.card hd (by omega) E D rfl
    have test := trial_ok low (by omega)
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at test
    let L := AddSubgroup.closure (C : Set G)
    let : Fintype L := Fintype.ofFinite L
    obtain ⟨B,eq,hb,num,gen⟩ := restrict_to L AddSubgroup.subset_closure hc
    have h := eq.trans size
    by_contra! bad
    have cost := involution_budget hb
    rw [h] at cost
    have hi := budget_cut ((card_le_card (filter_subset _ _)).trans h.le)
      (cost.trans_lt (num.trans_lt bad)) test.1.2
    have hB := walk_bounds high prior hb (gen le_rfl) (by omega) h.le hi
      (u := 0) (by omega) (by simpa using card_le_univ (sums B id)) (by rw [h]; exact test.2)
    omega

#print axioms all_slots
#print axioms walk_bounds
#print axioms proposed_prior

end Arxiv.«2612.03591».Tariffs
