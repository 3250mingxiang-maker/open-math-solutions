/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LongRate

/-!
# Combining the two loss estimates at each deletion
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bracket

open Finset Support Growth Fifth

def fifthFloor (k : ℕ) : ℕ := (k*k+4)/5

def reserveSide (k u : ℕ) : ℕ := min (u+2) (max k (fifthFloor k-2))

def cost (c u : ℕ) : ℕ :=
  let x := 2*c+1-min c 8
  max (debit 8 c u) (many (reserveSide c u) x (slope x (slots c)))

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}
  {u : ℕ}

theorem floor_le (hf : IsZeroSumFree C) : fifthFloor C.card ≤ (sums C id).card := by
  have := support_fifth hf
  unfold fifthFloor
  omega

theorem pay (hf : IsZeroSumFree C) (hc : 2 ≤ C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (inv : (involutions C).card ≤ 8) (rem : u+(sums C id).card ≤ Fintype.card G) :
    ∃ g ∈ C, cost C.card u + (sums (C.erase g) id).card ≤ (sums C id).card := by
  let b := reserveSide C.card u
  let x := width C 8
  let v := slope x (slots C.card)
  have hb : 0 < b := by unfold b reserveSide; omega
  have hlo : b+2 ≤ (sums C id).card := by
    have := pair_linear hf hc
    have := floor_le hf
    unfold b reserveSide
    omega
  have hhi : b+(sums C id).card ≤ Fintype.card G+2 := by unfold b reserveSide; omega
  change ∃ g ∈ C, max (debit 8 C.card u) (many b x v) +
    (sums (C.erase g) id).card ≤ (sums C id).card
  rcases le_total (many b x v) (debit 8 C.card u) with h|h
  · rw [max_eq_left h]
    exact one_debit hf hc gen inv rem
  rw [max_eq_right h]
  have rate : many b x v ≤ required b x v := by
    apply many_required hb <;> unfold v x Growth.slope width <;> omega
  obtain ⟨g,hg,loss⟩ := guaranteed_deletion hf hc gen inv (bounded_slots hf) hb hlo hhi
  exact ⟨g,hg,(Nat.add_le_add_right rate _).trans loss⟩

#print axioms floor_le
#print axioms pay

end Arxiv.«2612.03591».Bracket
