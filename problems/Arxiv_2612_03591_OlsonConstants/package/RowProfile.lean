/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CountRows
public import ChooseSigns

/-!
# Projecting an arbitrary free set along a prime subgroup
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q] {π : G →+ Q}
  {U : Finset Q} {q : Q}

theorem row_size (data : ProjectionData π j) (q : Q) (A : Finset G) :
    (row π A q).card ≤ p := by
  obtain ⟨x,hx⟩ := data.onto q
  obtain ⟨P,_,_,e,_⟩ := (row_lifts (A := A) data x hx).chart ∅
  rw [← e,card_image_of_injective _ (lift_injective data.inj x)]
  exact (card_le_univ P).trans_eq (ZMod.card p)

theorem profile (data : ProjectionData π j) (hp : 2 < p)
    (U : Finset Q) (no : 0 ∉ U) (cover : ∀ q : Q, q = 0 ∨ q ∈ U ∨ -q ∈ U)
    (hf : IsZeroSumFree A) :
    ∃ (a : ℕ) (b t : Q → ℕ), A.card = a + ∑ q ∈ U, b q ∧
      (∀ q, b q ≤ p) ∧ (∀ q, t q ≤ b q) ∧ Charged p U a b t := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2)]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  obtain ⟨D,R,size,sole,all,unmarked⟩ := signed_rows π U cover hf
  refine ⟨(row π D 0).card, fun q => (row π D q).card, fun q => (row π D q ∩ R).card,
    ?_,fun q => row_size data q _,fun _ => card_le_card inter_subset_left,?_⟩
  · have eq := collect_size π D (insert 0 U)
    rw [all,sum_insert no,size] at eq
    exact eq
  · exact row_count data h2 sole (unmarked _ (neg_zero.symm)) all no

#print axioms row_size
#print axioms profile

end Arxiv.«2612.03591».Fibres
