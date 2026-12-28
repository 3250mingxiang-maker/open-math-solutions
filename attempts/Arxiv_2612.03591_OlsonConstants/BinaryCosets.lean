/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import OneStep
public import Protect

/-!
# Divisibility of support by the number of sums of the involutions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support Moment

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A C I K X : Finset G} {i j m c b t d N : ℕ} {x : G}

theorem period_divides (closed : Subclosed K) (zero : 0 ∈ K)
    (stable : ∀ ⦃a b : G⦄, a ∈ X → b ∈ K → a-b ∈ X) :
    K.card ∣ X.card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases none : X = ∅
    · rw [none,card_empty]
      exact dvd_zero _
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr none
    let S := K.image (a-·)
    have inside : S ⊆ X := by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact stable ha hb
    have ain : a ∈ S := mem_image.mpr ⟨0,zero,sub_zero _⟩
    have count : S.card = K.card := card_image_of_injective _
      (fun _ _ h => sub_right_injective h)
    have less : X \ S ⊂ X :=
      ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub ha)).2 ain⟩
    have div : K.card ∣ (X \ S).card := by
      apply ih _ less
      intro y z hy hz
      obtain ⟨yx,ys⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨stable yx hz,fun h => ys ?_⟩
      obtain ⟨b,hb,eq⟩ := mem_image.mp h
      refine mem_image.mpr ⟨b-z,closed hb hz,?_⟩
      change a-b=y-z at eq
      rw [show a-(b-z)=a-b+z by abel,eq,sub_add_cancel]
    rw [← card_sdiff_add_card_eq_card inside,← count]
    exact dvd_add (by rwa [count]) dvd_rfl

theorem involution_closed (C : Finset G) : Subclosed (sums (involutions C) id) :=
  fun _ _ a b => binary_period Subset.rfl (fun _ h => (mem_filter.mp h).2) a b

theorem support_divides (ha : IsZeroSumFree C) :
    2^(involutions C).card ∣ (sums C id).card := by
  have size := distinct_binary_sums ha (show involutions C ⊆ C from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)
  rw [← size]
  exact period_divides (involution_closed C)
    (mem_sums.mpr ⟨∅,empty_subset _,sum_empty⟩)
    (fun _ _ ha hb => binary_period (filter_subset _ _) (fun _ h => (mem_filter.mp h).2) ha hb)

theorem involutions_in_order [Fintype G] (ha : IsZeroSumFree C) :
    2^(involutions C).card ∣ Fintype.card G := by
  rw [← card_univ,← distinct_binary_sums ha (show involutions C ⊆ C from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)]
  exact period_divides (involution_closed C)
    (mem_sums.mpr ⟨∅,empty_subset _,sum_empty⟩) (fun _ _ _ _ => mem_univ _)

#print axioms period_divides
#print axioms involution_closed
#print axioms support_divides
#print axioms involutions_in_order

end Arxiv.«2612.03591».Growth
