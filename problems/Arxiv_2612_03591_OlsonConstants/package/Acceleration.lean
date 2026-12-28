/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CurveLower
public import Flexible

/-!
# Combining deletion charges with estimates from the overlap function
-/

@[expose] public section

namespace Arxiv.«2612.03591».Tariffs

open Finset Support Moment Growth

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}
  {c i b N u m : ℕ}

def smaller (Y : ℕ → ℕ) (c u : ℕ) : ℕ := min (u+2) (max c (Y c-2))

def room (Y : ℕ → ℕ) (m c u : ℕ) : ℕ := max (Y m) (u+Y c)

/-- The rate is in thousandths. A zero rate means ordinary deletion. -/
def extra (c r : ℕ) := if r = 0 then 0 else r*c/1000+1

def profit (rat : ℕ → ℕ → ℕ → ℕ) (Y : ℕ → ℕ) (m i c u : ℕ) : ℕ :=
  let b := smaller Y c u
  let r := rat b (room Y m c u) c
  max (tariff c i b) (extra c r)

def CanStop (test : Finset G → Prop) (l i : ℕ) (rat : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (C : Finset G) (b N : ℕ), l < C.card → C.card ≤ 250 → IsZeroSumFree C →
    AddSubgroup.closure (C : Set G) = ⊤ → (involutions C).card ≤ i →
    b+2 ≤ (sums C id).card → b+(sums C id).card ≤ Fintype.card G+2 →
    N ≤ Fintype.card G → rat b N C.card ≠ 0 →
    (∀ x ∈ directions C, 1000*boundary (core C id) x ≤ rat b N C.card*C.card) →
    test C

variable {rat : ℕ → ℕ → ℕ → ℕ} {Y : ℕ → ℕ} {test : Finset G → Prop} {l : ℕ}

set_option maxHeartbeats 1000000

theorem accelerated_step (valid : CanStop test l i rat) (low : 1 ≤ l)
    (hf : IsZeroSumFree C) (cl : l < C.card) (cu : C.card ≤ 250)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (inv : (involutions C).card ≤ i)
    (rem : u+(sums C id).card ≤ Fintype.card G)
    (bound : Y C.card ≤ (sums C id).card) (order : Y m ≤ Fintype.card G) :
    test C ∨ ∃ g ∈ C, profit rat Y m i C.card u + (sums (C.erase g) id).card ≤
      (sums C id).card := by
  let b := smaller Y C.card u
  let N := room Y m C.card u
  let r := rat b N C.card
  have big := Fifth.pair_linear hf (by omega)
  have left : b+2 ≤ (sums C id).card := by unfold b smaller; omega
  have right : b+(sums C id).card ≤ Fintype.card G+2 := by unfold b smaller; omega
  have pos : 0 < b := by unfold b smaller; omega
  change test C ∨ ∃ g ∈ C, max (tariff C.card i b) (extra C.card r) +
    (sums (C.erase g) id).card ≤ _
  by_cases basic : extra C.card r ≤ tariff C.card i b
  · right
    rw [max_eq_left basic]
    exact pay_given proposed_prior hf (by omega) (by omega) gen inv
      (all_slots (by omega) cu) pos left right
  rw [max_eq_right (le_of_not_ge basic)]
  have ne : r ≠ 0 := by intro eq; simp [extra,eq] at basic
  obtain ⟨g,hg,d,loss,upper⟩ := minimal_erasure hf (by omega)
  by_cases small : 1000*d ≤ r*C.card
  · left
    refine valid C b N cl cu hf gen inv left right (by unfold N room; omega) ne ?_
    intro x hx
    exact (Nat.mul_le_mul_left _ (upper x hx)).trans small
  · right
    refine ⟨g,hg,?_⟩
    rw [extra,ite_eq_right ne]
    omega

theorem default_stop {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (low : 79 ≤ l) (small : i ≤ 8) :
    CanStop (G := G) Lift.Progression l i Threshold.pace := by
  intro C b N hc _ hf gen inv left right high ne cost
  obtain ⟨T,H,lo,pos,top,test⟩ := Threshold.paces ne
  exact Threshold.quiet_rate hf gen (inv.trans small) (by omega)
    lo pos left right (top.trans high) cost test

#print axioms accelerated_step
#print axioms default_stop

end Arxiv.«2612.03591».Tariffs
