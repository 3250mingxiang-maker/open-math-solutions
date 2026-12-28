/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Delay

/-!
# The leading constant for arbitrary finite abelian groups

No hypotheses on finite search tables, prime divisors, or Fourier estimates
enter this proof.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C : Finset G} {s m j w : ℕ}

theorem uniform_step (hf : IsZeroSumFree C) (hs : 1 ≤ s) (hi : C.card ≤ s*s)
    (hc : 11*s < C.card) (eq : j+C.card=m)
    (gen : AddSubgroup.closure (C : Set G) = ⊤) (inv : (involutions C).card ≤ 4*s)
    (rem : w+(sums C id).card ≤ Fintype.card G) (ready : Delay s j C.card w)
    (pot : (m-14*s)^2 ≤ 2*w+(C.card-11*s)^2) :
    ∃ x ∈ C, ∃ d : ℕ, d+(sums (C.erase x) id).card ≤ (sums C id).card ∧
      Delay s (j+1) (C.card-1) (w+d) ∧
      (m-14*s)^2 ≤ 2*(w+d)+(C.card-1-11*s)^2 := by
  by_cases early : j < 3*s
  · obtain ⟨x,hx,d,loss,gain⟩ := first_loss hf (by omega) gen rem
    exact ⟨x,hx,d,loss,delay_step hi ready gain,initial_cost eq early⟩
  have big := delay_done ready (by omega)
  obtain ⟨x,hx,d,loss,gain⟩ := near_loss hf hs hi hc gen inv rem big
  exact ⟨x,hx,d,loss,delay_pass big,loss_cost hc gain pot⟩

theorem uniform_chain (hs : 1 ≤ s) (hi : m ≤ s*s)
    (prior : ∀ B : Finset G, B.card < m → IsZeroSumFree B →
      (B.card-14*s)^2 ≤ 2*(sums B id).card)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (inv : (involutions C).card ≤ 4*s) (eq : j+C.card=m)
    (rem : w+(sums C id).card ≤ Fintype.card G) (ready : Delay s j C.card w)
    (pot : (m-14*s)^2 ≤ 2*w+(C.card-11*s)^2) :
    (m-14*s)^2 ≤ 2*(w+(sums C id).card) := by
  induction C using Finset.strongInductionOn generalizing j w with
  | _ C ih =>
    by_cases hc : 11*s < C.card
    case neg =>
      rw [show C.card-11*s=0 by omega] at pot
      omega
    obtain ⟨x,hx,d,loss,start,bound⟩ :=
      uniform_step hf hs (by omega) hc eq gen inv rem ready pot
    have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have he := card_erase_of_mem hx
    by_cases next : AddSubgroup.closure (C.erase x : Set G) = ⊤
    · have hI : involutions (C.erase x) ⊆ involutions C :=
        filter_subset_filter _ (erase_subset _ _)
      rw [← he] at start bound
      have aux := ih _ (erase_ssubset hx) hf' next ((card_le_card hI).trans inv)
        (show (j+1)+(C.erase x).card=m by omega) (w := w+d) (by omega) start bound
      omega
    · have hd := proper_halving hx gen next
      have hp := prior (C.erase x) (by omega) hf'
      have aux := subgroup_cost (by omega) (by omega) (rough_support hf') hp
      rw [show (C.erase x).card+1=C.card by omega] at aux
      omega

theorem uniform_support (hf : IsZeroSumFree C) (hs : 1 ≤ s) (hi : C.card ≤ s*s) :
    (C.card-14*s)^2 ≤ 2*(sums C id).card := by
  suffices ∀ m : ℕ, m ≤ s*s → ∀ (E : Type u) [AddCommGroup E] [Fintype E] [DecidableEq E],
      ∀ A : Finset E, A.card = m → IsZeroSumFree A →
        (m-14*s)^2 ≤ 2*(sums A id).card from
    this C.card hi G C rfl hf
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm E _ _ _ A he ha
    let L := AddSubgroup.closure (A : Set E)
    let : Fintype L := Fintype.ofFinite L
    obtain ⟨B,hsize,hb,hM,hgen⟩ := restrict_to L AddSubgroup.subset_closure ha
    have hB := hsize.trans he
    have hl : (m-14*s)^2 ≤ (B.card-11*s)^2 := Nat.pow_le_pow_left (by omega) _
    by_cases h : (sums B id).card ≤ B.card*B.card
    · have inv := rough_involutions hb (hB.le.trans hm) h
      have ready : Delay s 0 B.card 0 := Or.inl ⟨.inr (by decide), by simp⟩
      have hh := uniform_chain hs hm (fun D hD => ih D.card hD (hD.le.trans hm) L D rfl)
        hb (hgen le_rfl) inv (show 0+B.card=m by omega)
        (w := 0) (by simpa using card_le_univ (sums B id)) ready (by omega)
      omega
    · have l := Nat.pow_le_pow_left (Nat.sub_le B.card (11*s)) 2
      rw [sq B.card] at l
      omega

#print axioms uniform_step
#print axioms uniform_chain
#print axioms uniform_support

end Arxiv.«2612.03591».Growth
