/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ThinDoubles

/-!
# Uniform lower bounds at radii two and three
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Growth Moment

open scoped Pointwise

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
  {P T : Finset Q}

theorem double_case (data : Projection P T 0) (sign : ∀ x ∈ T, -x ∈ T) :
    3*T.card ≤ 2*(2 • T).card ∨ Fintype.card Q ≤ 2*(2 • T).card ∨
    3*T.card ≤ (P+T).card := by
  rw [two_nsmul]
  by_cases a : 3*T.card ≤ 2*(T+T).card
  · exact Or.inl a
  by_cases b : Fintype.card Q ≤ 2*(T+T).card
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (three_shifts data.some sign data.zero data.sym data.gen
    (lt_of_not_ge a) (lt_of_not_ge b)))

set_option maxHeartbeats 1200000

theorem first_two (data : Projection P T 0) (sign : ∀ x ∈ T, -x ∈ T) :
    min (12*Fintype.card Q + 12*(P.card+T.card)) (27*(P.card+T.card)) ≤
      12*mixed P T 2 := by
  obtain ⟨a,_,_,e⟩ := projection_estimates data
  have small := card_le_card data.small
  have wide := card_le_univ P
  have h := plus_card data.some P
  have g := plus_card data.some T
  rw [← two_nsmul] at g
  have := double_case data sign
  rw [mixed_two]
  omega

theorem next_shift (data : Projection P T 0) :
    min (3*Fintype.card Q) (3*(P+T).card+2*P.card) ≤ 3*(2 • P+T).card := by
  have hn : (P+T).Nonempty := Nonempty.add ⟨_,data.zero⟩ data.some
  have hi := signed_expansion data.zero data.sym data.gen hn
  rwa [add_right_comm,← two_nsmul] at hi

theorem first_three (data : Projection P T 0) (sign : ∀ x ∈ T, -x ∈ T) :
    min (12*Fintype.card Q +
      min (12*Fintype.card Q + 12*(P.card+T.card)) (27*(P.card+T.card)))
      (47*(P.card+T.card)) ≤ 12*mixed P T 3 := by
  by_cases full : Fintype.card Q ≤ (3 • P).card
  · have h := mixed_inc data.some P 2
    rw [show 2+1=3 from rfl] at h
    have := first_two data sign
    omega
  have form : mixed P T 3 =
      (3 • P).card+(2 • P+T).card+(P+2 • T).card+(3 • T).card := by
    norm_num [mixed,sum_range_succ]
  rw [form]
  have gt : (2 • T).card ≤ (3 • T).card := by
    rw [show 3 = 2+1 from rfl,succ_nsmul]
    exact plus_card data.some _
  have hg : (P+T).card ≤ (P+2 • T).card := by
    rw [two_nsmul,← add_assoc]
    exact plus_card data.some _
  have hg' := plus_card data.some P
  have hi := next_shift data
  have hl := plus_card data.some (2 • P)
  have ht := plus_card data.some T
  rw [← two_nsmul] at ht
  obtain ⟨a,b,_,e⟩ := projection_estimates data
  have small := card_le_card data.small
  have g := double_case data sign
  have old := first_two data sign
  rw [mixed_two] at old
  omega

#print axioms double_case
#print axioms first_two
#print axioms next_shift
#print axioms first_three

end Arxiv.«2612.03591».Lift
