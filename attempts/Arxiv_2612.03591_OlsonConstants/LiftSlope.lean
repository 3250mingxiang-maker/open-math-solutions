/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MixedWords

/-!
# A linear lower bound at every radius from the first four radii
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
  {P T : Finset Q} {c : ℕ}

theorem two_lifts (data : Projection P T c) :
    41*c ≤ 10*mixed P T 2 := by
  obtain ⟨a,_,_,e⟩ := projection_estimates data
  have small := card_le_card data.small
  have size := data.size
  have order := data.order
  have h := plus_card data.some P
  have g := plus_card data.some T
  rw [← two_nsmul] at g
  rw [mixed_two]
  omega

theorem three_lifts (data : Projection P T c) :
    67*c ≤ 10*mixed P T 3 := by
  have form : mixed P T 3 =
      (3 • P).card+(2 • P+T).card+(P+2 • T).card+(3 • T).card := by
    norm_num [mixed,sum_range_succ]
  rw [form]
  have gt : T.card ≤ (3 • T).card := by
    have ht := (plus_card data.some T).trans (plus_card data.some _)
    rw [← two_nsmul,← succ_nsmul,show 2+1 = 3 from rfl] at ht
    exact ht
  have hg : (P+T).card ≤ (P+2 • T).card := by
    rw [two_nsmul,← add_assoc]
    exact plus_card data.some _
  have hg' := plus_card data.some P
  have hn : (P+T).Nonempty := Nonempty.add ⟨_,data.zero⟩ data.some
  have hi := signed_expansion data.zero data.sym data.gen hn
  rw [add_right_comm,← two_nsmul] at hi
  have hl := plus_card data.some (2 • P)
  obtain ⟨a,b,_,e⟩ := projection_estimates data
  have small := card_le_card data.small
  have size := data.size
  have order := data.order
  omega

theorem far_words (data : Projection P T c) (j : ℕ) (far : 4 ≤ j) :
    26*c ≤ 10*(j • P).card := by
  induction j,far using Nat.le_induction with
  | base =>
    obtain ⟨_,_,d,_⟩ := projection_estimates data
    have small := card_le_card data.small
    have size := data.size
    have order := data.order
    omega
  | succ j _ ih =>
    rw [succ_nsmul]
    exact ih.trans (Nat.mul_le_mul_left _ (plus_card ⟨_,data.zero⟩ _))

theorem lift_slope (data : Projection P T c) (r : ℕ) :
    26*r*c ≤ 10*mixed P T r + 11*c := by
  by_cases small : r < 3
  · interval_cases r
    · simp
    · have := data.size
      norm_num [mixed,sum_range_succ]
      omega
    · have := two_lifts data
      omega
  have large : 3 ≤ r := by omega
  clear small
  induction r,large using Nat.le_induction with
  | base =>
    have := three_lifts data
    omega
  | succ j h ih =>
    have := far_words data (j+1) (by omega)
    have := mixed_inc data.some P j
    rw [Nat.mul_succ,add_mul]
    omega

#print axioms two_lifts
#print axioms three_lifts
#print axioms far_words
#print axioms lift_slope

end Arxiv.«2612.03591».Lift
