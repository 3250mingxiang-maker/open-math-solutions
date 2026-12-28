/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Acceleration

/-!
# Restoration paths from checked deletion schedules
-/

@[expose] public section

namespace Arxiv.«2612.03591».Tariffs

open Finset Support Moment Growth

open Threshold

/-- At size l+j, u is a certified lower bound on the accumulated loss. -/
def excursion (rat : ℕ → ℕ → ℕ → ℕ) (Y : ℕ → ℕ) (m l t i : ℕ) : ℕ → ℕ → Bool
  | 0,u => decide (t < u+Y l)
  | j+1,u =>
    let c := l+j+1
    decide (t < u+Y c) ||
      (decide (t < u+2*Y (c-1) ∧ 5*t ≤ 5*u+3*c*(c+1)) &&
        excursion rat Y m l t i j (u+profit rat Y m i c u))

def traceTest (rat : ℕ → ℕ → ℕ → ℕ) (Y : ℕ → ℕ) (m l t i : ℕ) : Bool :=
  excursion rat Y m l t i (m-l) 0

variable {m c l j u t i : ℕ} {rat : ℕ → ℕ → ℕ → ℕ} {Y : ℕ → ℕ}

theorem excursion_next (step : excursion rat Y m l t i (j+1) u = true)
    (hc : c = l+j+1) (lo : u+Y c ≤ t) :
    t < u+2*Y (c-1) ∧
      5*t ≤ 5*u+3*c*(c+1) ∧
      excursion rat Y m l t i j (u+profit rat Y m i c u) = true := by
  subst c
  simp only [excursion,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at step
  exact and_assoc.mp (step.resolve_left (not_lt.mpr lo))

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A C : Finset G}

set_option maxHeartbeats 1600000

variable {goal : Finset G → Prop}

theorem excursion_valid (allow : CanStop goal l i rat) (hl : 1 ≤ l) (top : m ≤ 250)
    (prior : ∀ D ⊆ A, Y D.card ≤ (sums D id).card)
    (ha : IsZeroSumFree A) (hm : A.card = m)
    (loss : u+(sums C id).card ≤ (sums A id).card)
    (limit : (sums A id).card ≤ t)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (inv : (involutions A).card ≤ i)
    (way : Route C A) (he : C.card = l+j)
    (test : excursion rat Y m l t i j u = true) :
    ∃ B, l < B.card ∧ Route B A ∧ goal B := by
  induction j generalizing u C with
  | zero =>
    simp only [excursion,decide_eq_true_eq] at test
    have lb := prior _ way.1
    rw [he,add_zero] at lb
    omega
  | succ j ih =>
    have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans way.1)
    have hs : involutions C ⊆ involutions A := filter_subset_filter _ way.1
    have lb := prior _ way.1
    obtain ⟨ret,route,step⟩ := excursion_next test (show C.card = l+j+1 by omega) (by omega)
    have high : Y m ≤ Fintype.card G := hm ▸ (prior A Subset.rfl).trans (card_le_univ _)
    have sizeC := card_le_card way.1
    rcases accelerated_step allow hl hf (by omega) (by omega) gen ((card_le_card hs).trans inv)
        (loss.trans (card_le_univ _)) lb high with found|⟨g,hg,paid⟩
    · exact ⟨C,by omega,way,found⟩
    have size := card_erase_of_mem hg
    have keep : AddSubgroup.closure (C.erase g : Set G) = ⊤ := by
      by_contra bad
      have eq := proper_halving hg gen bad
      have lower := prior (C.erase g) ((erase_subset _ _).trans way.1)
      rw [size] at lower
      omega
    exact ih (u := u+profit rat Y m i C.card u) (by omega) keep
      (route_erase hg way (by omega)) (by omega) step

theorem trace_sound (allow : CanStop goal l i rat) (hl : 1 ≤ l) (hm : l ≤ A.card)
    (top : A.card ≤ 250) (ha : IsZeroSumFree A)
    (prior : ∀ D ⊆ A, Y D.card ≤ (sums D id).card)
    (limit : (sums A id).card ≤ t) (cut : t+1 ≤ 2^(i+1)*(A.card-i))
    (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (test : traceTest rat Y A.card l t i = true) :
    ∃ B, l < B.card ∧ Route B A ∧ goal B := by
  have inv : (involutions A).card ≤ i :=
    budget_cut (card_le_card (filter_subset _ _))
      ((involution_budget ha).trans_lt (Nat.lt_succ_of_le limit)) cut
  exact excursion_valid allow hl top prior ha rfl (by omega) limit gen inv
    (route_self _) (by omega) test

#print axioms excursion_next
#print axioms excursion_valid
#print axioms trace_sound

end Arxiv.«2612.03591».Tariffs
