/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Quotations0
public import Quotations4
public import Quotations8
public import Quotations12
public import Quotations16

/-!
# Index of certified rates
-/

@[expose] public section

namespace Arxiv.«2612.03591».Rates

open Finset Support Moment Growth Threshold Tariffs

def fallback : Quote :=
  ⟨⟨14000,28000,4740⟩,19000,⟨1100,[
      ⟨1000,1100,[⟨5000,5533,8570⟩,⟨600,7231,10000⟩]⟩,
      ⟨2000,1100,[⟨5600,5039,7810⟩,⟨1400,6732,10000⟩]⟩,
      ⟨3000,1085,[⟨6400,4469,6920⟩,⟨2600,6028,9340⟩,⟨200,6310,9780⟩]⟩,
      ⟨3800,1015,[⟨7000,3991,6180⟩,⟨4000,5425,8400⟩,⟨1000,5837,9040⟩,⟨200,5887,9120⟩,⟨0,5892,9130⟩]⟩,
      ⟨4200,963,[⟨7400,3745,5800⟩,⟨4600,5111,7920⟩,⟨1600,5567,8620⟩,⟨400,5651,8750⟩,⟨0,5665,8780⟩]⟩,
      ⟨4500,915,[⟨7600,3560,5510⟩,⟨5000,4877,7550⟩,⟨2000,5352,8290⟩,⟨600,5464,8460⟩,⟨200,5490,8500⟩,⟨0,5496,8510⟩]⟩,
      ⟨4700,880,[⟨7800,3436,5320⟩,⟨5400,4721,7310⟩,⟨2400,5200,8060⟩,⟨800,5328,8250⟩,⟨200,5361,8300⟩,⟨0,5371,8320⟩,⟨0,5375,8330⟩]⟩,
      ⟨5000,820,[⟨8000,3251,5030⟩,⟨5800,4494,6960⟩,⟨3000,4972,7700⟩,⟨1200,5113,7920⟩,⟨600,5161,7990⟩,⟨200,5178,8020⟩,⟨0,5186,8030⟩,⟨0,5189,8040⟩]⟩
    ]⟩⟩

def library : List (List Quote) :=
  [page0,page1,page2,page3,page4,page5,page6,page7,page8,page9,page10,page11,page12,page13,page14,page15,page16,page17,page18]

def rateBook (j : ℕ) : Quote :=
  (library.getD (j/16) []).getD (j%16) fallback

theorem fallback_ok : checked fallback = true := by
  decide +kernel

theorem checked_library : library.all (fun l => l.all checked) = true := by
  simp only [library,List.all_cons,List.all_nil,page0_ok,page1_ok,page2_ok,page3_ok,page4_ok,page5_ok,page6_ok,page7_ok,page8_ok,page9_ok,page10_ok,page11_ok,page12_ok,page13_ok,page14_ok,page15_ok,page16_ok,page17_ok,page18_ok,Bool.and_self]

theorem valid_book : ValidBook rateBook := by
  intro j
  apply get_checked _ fallback_ok
  generalize j/16 = i
  have h := checked_library
  generalize library = l at h ⊢
  induction l generalizing i with
  | nil => simp [List.getD]
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    cases i
    · exact h.1
    · exact ih _ h.2

#print axioms fallback_ok
#print axioms checked_library
#print axioms valid_book

end Arxiv.«2612.03591».Rates
