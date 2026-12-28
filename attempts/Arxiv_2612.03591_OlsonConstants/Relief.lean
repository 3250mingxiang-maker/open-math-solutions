/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rate

/-!
# A near-linear loss after the complement has grown
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C : Finset G} {s : ℕ}

theorem rough_capacity (hf : IsZeroSumFree C) (hi : C.card ≤ s*s)
    (H : Finset G) (hz : 0 ∈ H) (hs : Subclosed H) (lt : H.card < C.card) :
    (C ∩ H).card ≤ 4*s := by
  let L := subgroup H hz hs
  let : Fintype L := Fintype.ofFinite L
  have size : Fintype.card L = H.card := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_coe_finset H
  have sub : ((C ∩ H : Finset G) : Set G) ⊆ L := fun _ hx => (mem_inter.mp hx).2
  have hf' : IsZeroSumFree (C ∩ H) := fun _ h => hf _ (h.trans inter_subset_left)
  obtain ⟨B,he,hb,_,_⟩ := restrict_to L sub hf'
  rw [← he]
  have hM := card_le_univ (sums B id)
  have hp := rough_support hb
  by_contra! h
  nlinarith [Nat.mul_le_mul h.le h.le]

omit [Fintype G] in
theorem rough_involutions (hf : IsZeroSumFree C) (hi : C.card ≤ s*s)
    (hm : (sums C id).card ≤ C.card*C.card) :
    (involutions C).card ≤ 4*s := by
  have h₁ : 2^(involutions C).card ≤ (sums C id).card :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (involution_budget hf)
  have h₂ : C.card*C.card ≤ 2^(4*s) := by
    rw [mul_comm 4, pow_mul]
    have : C.card ≤ 2^s * 2^s :=
      hi.trans (Nat.mul_le_mul s.lt_two_pow_self.le s.lt_two_pow_self.le)
    exact (Nat.mul_le_mul this this).trans_eq (by ring)
  by_contra! h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge (h₁.trans (hm.trans h₂))

theorem near_loss (hf : IsZeroSumFree C) (hs : 1 ≤ s)
    (hi : C.card ≤ s*s) (hc : 11*s < C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (inv : (involutions C).card ≤ 4*s)
    {w : ℕ} (rem : w+(sums C id).card ≤ Fintype.card G) (big : s*C.card ≤ 4*w) :
    ∃ g ∈ C, ∃ d : ℕ, d+(sums (C.erase g) id).card ≤ (sums C id).card ∧
      C.card ≤ d+10*s := by
  let b := (s*C.card)/4+2
  have hb : 0 < b := by unfold b; omega
  have bl : s*C.card+3 ≤ 4*b := by unfold b; omega
  have cu : C.card*C.card ≥ 4*(s*C.card)+62 := by
    nlinarith [Nat.mul_le_mul_right C.card (show 11*s+1 ≤ C.card by omega),
      Nat.mul_le_mul_right C.card hs]
  have lo : b+2 ≤ (sums C id).card := by
    have := rough_support hf
    unfold b
    omega
  have up : b+(sums C id).card ≤ Fintype.card G+2 := by unfold b; omega
  have card : 2 ≤ C.card := by omega
  obtain ⟨g,hg,loss⟩ := guaranteed_deletion hf card gen inv (rough_capacity hf hi) hb lo up
  refine ⟨g,hg,_,loss,near_rate hb ?_ ?_ ?_ ?_ ?_ bl hi (by omega)⟩ <;>
    simp only [slope, width] <;> omega

#print axioms rough_capacity
#print axioms rough_involutions
#print axioms near_loss

end Arxiv.«2612.03591».Growth
