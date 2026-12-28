/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FifthSchedule

/-!
# Every free set of size m has at least m²/5 subset sums
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fifth

open Finset Support Moment Growth

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem fifth_chain {m I u : ℕ}
    (prior : ∀ B : Finset G, B.card < m → IsZeroSumFree B →
      B.card*B.card ≤ 5*(sums B id).card)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (cl : 1 ≤ C.card) (cu : C.card ≤ m) (hi : (involutions C).card ≤ I)
    (rem : u+(sums C id).card ≤ Fintype.card G)
    (test : passes m I (C.card-1) u = true) :
    m*m ≤ 5*(u+(sums C id).card) := by
  induction C using Finset.strongInductionOn generalizing u with
  | _ C ih =>
    by_cases h₂ : 2 ≤ C.card
    case neg =>
      have hm := linear_support hf
      rw [show C.card-1=0 by omega,passes,decide_eq_true_eq] at test
      omega
    obtain ⟨bound,step⟩ := passes_step h₂ test
    obtain ⟨x,hx,loss⟩ := one_debit hf h₂ gen hi rem
    have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have he := card_erase_of_mem hx
    by_cases next : AddSubgroup.closure (C.erase x : Set G) = ⊤
    · have hI : involutions (C.erase x) ⊆ involutions C :=
        filter_subset_filter _ (erase_subset _ _)
      have h := ih _ (erase_ssubset hx) hf' next (by omega) (by omega)
        ((card_le_card hI).trans hi) (u := u+debit I C.card u) (by omega) (by rwa [he])
      omega
    · have hd := proper_halving hx gen next
      have hp := prior (C.erase x) (by omega) hf'
      rw [he] at hp
      rw [mul_assoc 2] at bound
      omega

theorem support_fifth (hf : IsZeroSumFree C) :
    C.card*C.card ≤ 5*(sums C id).card := by
  suffices ∀ m : ℕ, ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E],
      ∀ A : Finset E, A.card = m → IsZeroSumFree A → m*m ≤ 5*(sums A id).card from
    this C.card G C rfl hf
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E _ _ _ A he ha
    by_cases h : 4 ≤ m
    case neg =>
      have := linear_support ha
      nlinarith [Nat.mul_le_mul_right m (show m ≤ 3 by omega)]
    let L := AddSubgroup.closure (A : Set E)
    let : Fintype L := Fintype.ofFinite L
    obtain ⟨B,hsize,hb,hM,hgen⟩ := restrict_to L AddSubgroup.subset_closure ha
    have hB := hsize.trans he
    by_contra! fail
    have hbgt := involution_budget hb
    rw [hB] at hbgt
    have hi : (involutions B).card ≤ m := (card_le_card (filter_subset _ _)).trans hB.le
    obtain ⟨I,hI,test⟩ := fifth_schedule h hi (by omega)
    have hc := fifth_chain (m := m) (fun D hD => ih D.card hD L D rfl) hb
      (hgen le_rfl) (by omega) (by omega) hI (u := 0)
      (by simpa using card_le_univ (sums B id)) (by rwa [hB])
    omega

#print axioms fifth_chain
#print axioms support_fifth

end Arxiv.«2612.03591».Fifth
