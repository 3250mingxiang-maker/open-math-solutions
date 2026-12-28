/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FirstLifts

/-!
# A fourth word count and full-rate growth thereafter
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Growth Moment

open scoped Pointwise

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
  {P T : Finset Q}

set_option maxHeartbeats 1200000

theorem first_four (data : Projection P T 0) (sign : ∀ x ∈ T, -x ∈ T) :
    min (12*Fintype.card Q + 12*mixed P T 3) (69*(P.card+T.card)) ≤
      12*mixed P T 4 := by
  by_cases full : Fintype.card Q ≤ (4 • P).card
  · have h := mixed_inc data.some P 3
    rw [show 3+1=4 from rfl] at h
    omega
  have form : mixed P T 4 =
      (4 • P).card+(3 • P+T).card+(2 • P+2 • T).card+
      (P+3 • T).card+(4 • T).card := by
    norm_num [mixed,sum_range_succ]
  rw [form]
  have gt : (2 • T).card ≤ (4 • T).card := by
    have ht := (plus_card data.some (2 • T)).trans (plus_card data.some _)
    rw [← succ_nsmul,← succ_nsmul,show 2+1+1=4 from rfl] at ht
    exact ht
  have hg : (P+T).card ≤ (P+3 • T).card := by
    rw [show 3 = 2+1 from rfl,succ_nsmul,two_nsmul,← add_assoc,← add_assoc]
    exact (plus_card data.some _).trans (plus_card data.some _)
  have hl : (2 • P+T).card ≤ (2 • P+2 • T).card := by
    rw [two_nsmul T,← add_assoc]
    exact plus_card data.some _
  have hn : (2 • P+T).Nonempty := by
    have p : P.Nonempty := ⟨_,data.zero⟩
    rw [two_nsmul]
    exact (p.add p).add data.some
  have hi := signed_expansion data.zero data.sym data.gen hn
  rw [add_right_comm,← succ_nsmul,show 2+1=3 from rfl] at hi
  have h := next_shift data
  have ht := plus_card data.some T
  rw [← two_nsmul] at ht
  obtain ⟨_,_,d,e⟩ := projection_estimates data
  have small := card_le_card data.small
  have h' := plus_card data.some P
  have g := double_case data sign
  omega

theorem after_four (data : Projection P T 0) (j : ℕ) (far : 5 ≤ j) :
    min (6*Fintype.card Q) (11*(P.card+T.card)) ≤ 6*(j • P).card := by
  induction j,far using Nat.le_induction with
  | base =>
    obtain ⟨_,_,d,_⟩ := projection_estimates data
    have small := card_le_card data.small
    have non : (4 • P).Nonempty := by
      have p : P.Nonempty := ⟨_,data.zero⟩
      rw [show 4 = 2+2 from rfl,add_smul,two_nsmul]
      exact (p.add p).add (p.add p)
    have step := signed_expansion data.zero data.sym data.gen non
    rw [← succ_nsmul,show 4+1=5 from rfl] at step
    omega
  | succ j _ ih =>
    rw [succ_nsmul]
    exact ih.trans (Nat.mul_le_mul_left _ (plus_card ⟨_,data.zero⟩ _))

#print axioms first_four
#print axioms after_four

end Arxiv.«2612.03591».Lift
