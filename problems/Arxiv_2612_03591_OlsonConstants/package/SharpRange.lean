/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Program
public import JointProof

/-!
# A finite schedule for each involution count suffices through size 146
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Schedules Rates

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A C : Finset G} {f : G → G × ℤ}
  {h L R m B k s u v W : ℕ}


theorem at_most_six (ha : IsZeroSumFree A)
    (lo : 96 ≤ A.card) (hi : A.card < 147) (crit : Critical A) :
    (involutions A).card ≤ 6 := by
  have bound : (sums A id).card < A.card*(A.card+1)/2 := by
    rcases crit with small|⟨_,bad⟩
    · rw [Nat.mul_succ]
      omega
    have := card_le_univ (sums A id)
    omega
  have cap : A.card*(A.card+1)/2 ≤ 2^(6+1)*(A.card-6) := by
    have := Nat.mul_le_mul_left A.card (show A.card+1 ≤ 147 by omega)
    omega
  exact Tariffs.budget_cut (card_le_card (filter_subset _ _))
    ((involution_budget ha).trans_lt bound) cap

def Enough (f : Book) : Prop :=
  ∀ i : ℕ, i ≤ 6 → ∃ (Y : ℕ → ℕ) (P : Plan), Certified f Y P i

theorem sharp_from_schedules (prefixProof : Prefix 63) {f : Book}
    (valid : ValidBook f) (data : Enough f) : FromSize 96 := by
  refine from_generation (by decide) ?_
  intro E _ _ _ D hm ha gen
  by_cases big : 147 ≤ D.card
  · exact from_147 E D big ha
  by_cases crit : Critical D
  case neg => exact outside crit
  obtain ⟨Y,P,test⟩ := data _ (at_most_six ha hm (by omega) crit)
  have prior := support_schedule prefixProof valid test
  exact estimate_row prefixProof valid ha gen rfl hm (by omega)
    (fun L _ _ _ B lt => prior L B (by omega)) (test _ (by omega))

theorem all_asymptotic (sharp : FromSize 96) (G : Type) [AddCommGroup G] [Fintype G] :
    StrongAsymptotic G := by
  classical
  intro D low hd
  have e := sharp G D low hd
  exact ⟨e.1.trans (card_le_univ _),e.2⟩

#print axioms at_most_six
#print axioms sharp_from_schedules
#print axioms all_asymptotic

end Arxiv.«2612.03591».Threshold
