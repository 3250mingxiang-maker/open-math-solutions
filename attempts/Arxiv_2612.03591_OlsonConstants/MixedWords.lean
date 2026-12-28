/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Cylinder

/-!
# Elementary expansion and the sum over switched letters
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q] {P T X : Finset Q}

theorem plus_card (hn : T.Nonempty) (X : Finset Q) : X.card ≤ (X+T).card := by
  obtain ⟨t,ht⟩ := hn
  exact card_le_card_of_injOn (· + t) (fun _ hx => add_mem_add hx ht)
    (fun _ _ _ _ h => add_right_cancel h)

theorem signed_expansion [Fintype Q] (zero : 0 ∈ P) (sym : ∀ x ∈ P, -x ∈ P)
    (gen : AddSubgroup.closure (P : Set Q) = ⊤) (hn : X.Nonempty) :
    min (3*Fintype.card Q) (3*X.card+2*P.card) ≤ 3*(X+P).card := by
  by_cases proper : (X+P).card < Fintype.card Q
  · have le : P.card ≤ (X+P).card := by rw [add_comm]; exact plus_card hn _
    obtain ⟨H,atom,hz⟩ := origin_atom (le.trans_lt proper)
    have hs : Subclosed H := fun _ _ => atom_closed zero sym atom hz
    have cosets := three_cosets hz hs zero sym gen atom.test.2
    have upper := atom.least X ⟨hn,proper⟩
    have lower := card_le_card (subset_add_right P hz)
    have := gain_eq zero X
    have := gain_eq zero H
    omega
  · omega

def mixed (P T : Finset Q) (r : ℕ) : ℕ :=
  ∑ i ∈ range (r+1), ((r-i) • P + i • T).card

theorem mixed_inc (hn : T.Nonempty) (P : Finset Q) (r : ℕ) :
    mixed P T r + ((r+1) • P).card ≤ mixed P T (r+1) := by
  rw [mixed,mixed,sum_range_succ' _ (r+1)]
  simp only [Nat.sub_zero,zero_smul,add_zero]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro i _
  rw [Nat.succ_sub_succ_eq_sub,succ_nsmul,← add_assoc]
  exact plus_card hn _

theorem mixed_two (P T : Finset Q) :
    mixed P T 2 = (2 • P).card+(P+T).card+(2 • T).card := by
  norm_num [mixed,sum_range_succ]

variable [Fintype Q]

structure Projection (P T : Finset Q) (c : ℕ) : Prop where
  zero : 0 ∈ P
  sym : ∀ x ∈ P, -x ∈ P
  gen : AddSubgroup.closure (P : Set Q) = ⊤
  small : T ⊆ P
  some : T.Nonempty
  size : 19*c ≤ 10*(P.card+T.card)
  order : 26*c ≤ 10*Fintype.card Q

variable {c : ℕ}

theorem projection_estimates (data : Projection P T c) :
    min (3*Fintype.card Q) (5*P.card) ≤ 3*(2 • P).card ∧
    min (3*Fintype.card Q) (7*P.card) ≤ 3*(3 • P).card ∧
    min (3*Fintype.card Q) (9*P.card) ≤ 3*(4 • P).card ∧
    min (3*Fintype.card Q) (3*T.card+2*P.card) ≤ 3*(P+T).card := by
  have bound {X : Finset Q} (hn : X.Nonempty) := signed_expansion data.zero data.sym data.gen hn
  have pn : P.Nonempty := ⟨_,data.zero⟩
  have hn : (2 • P).Nonempty := by
    rw [show 2 = 1+1 from rfl,succ_nsmul,one_smul]
    exact pn.add pn
  have hn' : (3 • P).Nonempty := by
    rw [show 3 = 2+1 from rfl,succ_nsmul]
    exact hn.add pn
  have a := bound pn
  have b := bound hn
  have d := bound hn'
  have e := bound data.some
  rw [add_comm T] at e
  rw [show P+P = 2 • P from (two_nsmul P).symm] at a
  rw [← succ_nsmul] at b d
  rw [show 2+1 = 3 from rfl] at b
  rw [show 3+1 = 4 from rfl] at d
  exact ⟨by omega,by omega,by omega,e⟩

#print axioms plus_card
#print axioms signed_expansion
#print axioms mixed_inc
#print axioms mixed_two
#print axioms projection_estimates

end Arxiv.«2612.03591».Lift
