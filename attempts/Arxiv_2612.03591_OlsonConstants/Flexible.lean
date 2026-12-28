/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Pace

/-!
# Applying the variable estimates in a finite descent
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

/-- At size l+j, u is a certified lower bound on the accumulated loss. -/
def descentTest (m l : ℕ) : ℕ → ℕ → Bool
  | 0,u => decide (m*(m+1)/2 < u+baseline l)
  | j+1,u =>
    let c := l+j+1
    let t := m*(m+1)/2
    decide (t < u+baseline c) ||
      (decide (t < u+2*baseline (c-1) ∧ 5*t ≤ 5*u+3*c*(c+1)) &&
        descentTest m l j (u+gain m c u))

def rangeTest (m l : ℕ) : Bool := descentTest m l (m-l) 0

variable {m c l j u : ℕ}

theorem descent_next (step : descentTest m l (j+1) u = true)
    (hc : c = l+j+1) (lo : u+baseline c ≤ m*(m+1)/2) :
    m*(m+1)/2 < u+2*baseline (c-1) ∧
      5*(m*(m+1)/2) ≤ 5*u+3*c*(c+1) ∧
      descentTest m l j (u+gain m c u) = true := by
  subst c
  simp only [descentTest,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at step
  exact and_assoc.mp (step.resolve_left (not_lt.mpr lo))

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A C : Finset G}

set_option maxHeartbeats 1600000

theorem descent_valid (hl : 80 ≤ l) (ha : IsZeroSumFree A) (hm : A.card = m)
    (loss : u+(sums C id).card ≤ (sums A id).card)
    (limit : 2*(sums A id).card ≤ m*(m+1))
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (inv : (involutions A).card ≤ 8)
    (way : Route C A) (he : C.card = l+j)
    (test : descentTest m l j u = true) :
    ∃ B, l < B.card ∧ Route B A ∧ Lift.Progression B := by
  induction j generalizing u C with
  | zero =>
    simp only [descentTest,decide_eq_true_eq] at test
    have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.1)
    have lb := baseline_bound hf
    rw [he,add_zero] at lb
    omega
  | succ j ih =>
    have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.1)
    have hs : involutions C ⊆ involutions A := filter_subset_filter _ way.1
    have lb := baseline_bound hf
    obtain ⟨ret,route,step⟩ := descent_next test (show C.card = l+j+1 by omega) (by omega)
    have high : baseline m ≤ Fintype.card G := hm ▸ (baseline_bound ha).trans (card_le_univ _)
    rcases pace_bound hf gen ((card_le_card hs).trans inv) (by omega)
        (loss.trans (card_le_univ _)) high with found|⟨g,hg,paid⟩
    · exact ⟨C,by omega,way,found⟩
    have size := card_erase_of_mem hg
    have keep : AddSubgroup.closure (C.erase g : Set G) = ⊤ := by
      by_contra bad
      have eq := proper_halving hg gen bad
      have lower := baseline_bound (A := C.erase g) (fun _ h =>
        hf _ (h.trans (erase_subset _ _)))
      rw [size] at lower
      omega
    exact ih (u := u+gain m C.card u) (by omega) keep
      (route_erase hg way (by omega)) (by omega) step

theorem tested_descent (hl : 80 ≤ l) (hm : l ≤ A.card) (top : A.card < 1000)
    (ha : IsZeroSumFree A) (limit : 2*(sums A id).card ≤ A.card*(A.card+1))
    (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (test : rangeTest A.card l = true) :
    ∃ B, l < B.card ∧ Route B A ∧ Lift.Progression B := by
  have inv : (involutions A).card ≤ 8 := by
    refine Bracket.eight (lo := A.card) (t := (sums A id).card+1)
      (card_le_card (filter_subset _ _)) ?_ (Nat.lt_succ_of_le (involution_budget ha))
    have := Nat.sub_add_cancel (show 8 ≤ A.card by omega)
    nlinarith [Nat.mul_le_mul_right A.card (show A.card ≤ 999 by omega)]
  exact descent_valid hl ha rfl (by omega) limit gen inv (route_self _) (by omega) test

#print axioms descent_next
#print axioms descent_valid
#print axioms tested_descent

end Arxiv.«2612.03591».Threshold
