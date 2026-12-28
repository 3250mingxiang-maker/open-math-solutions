/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Warm

/-!
# A uniform quadratic lower bound

The deletion potential invokes induction only when a deletion leaves a proper
subgroup. All other deletions are in the same finite ambient group.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem rough_chain {m j w : ℕ}
    (prior : ∀ B : Finset G, B.card < m → IsZeroSumFree B →
      B.card*B.card + 2 ≤ 16*(sums B id).card)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (hc : 1 ≤ C.card) (eq : j+C.card=m) (hw : Warm j C.card w)
    (rem : w+(sums C id).card ≤ Fintype.card G)
    (bound : m*m ≤ 16*w+2*(C.card-1)*(C.card-1)+2) :
    m*m+2 ≤ 16*(w+(sums C id).card) := by
  induction C using Finset.strongInductionOn generalizing j w with
  | _ C ih =>
    by_cases h₂ : 2 ≤ C.card
    case neg =>
      have hm := linear_support hf
      rw [show C.card-1=0 by omega] at bound
      omega
    obtain ⟨x,hx,d,loss,gain⟩ := first_loss hf h₂ gen rem
    have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have he := card_erase_of_mem hx
    by_cases next : AddSubgroup.closure (C.erase x : Set G) = ⊤
    · have step := warm_step hw gain
      have pot := potential_step h₂ eq hw gain bound
      rw [← he] at step pot
      have aux := ih _ (erase_ssubset hx) hf' next (by omega)
        (show (j+1)+(C.erase x).card=m by omega) step (by omega) pot
      omega
    · have hd := proper_halving hx gen next
      have hp := prior (C.erase x) (by omega) hf'
      rw [he] at hp
      rw [mul_assoc 2] at bound
      omega

theorem rough_support (hf : IsZeroSumFree C) :
    C.card*C.card+2 ≤ 16*(sums C id).card := by
  suffices ∀ m : ℕ, ∀ (E : Type u) [AddCommGroup E] [Fintype E] [DecidableEq E],
      ∀ A : Finset E, A.card = m → IsZeroSumFree A → m*m+2 ≤ 16*(sums A id).card from
    this C.card G C rfl hf
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E _ _ _ A he ha
    by_cases h : 1 ≤ m
    case neg =>
      have := linear_support ha
      rw [show m=0 by omega]
      omega
    let L := AddSubgroup.closure (A : Set E)
    let : Fintype L := Fintype.ofFinite L
    obtain ⟨B,hsize,hb,hM,hgen⟩ := restrict_to L AddSubgroup.subset_closure ha
    have hB := hsize.trans he
    have hw : Warm 0 B.card 0 := Or.inr (by decide)
    have hc := rough_chain (m := m) (fun D hD => ih D.card hD L D rfl) hb
      (hgen le_rfl) (by omega) (by omega) hw (by simpa using card_le_univ (sums B id))
      (by rw [hB]; exact potential_start m h)
    omega

#print axioms rough_chain
#print axioms rough_support

end Arxiv.«2612.03591».Growth
