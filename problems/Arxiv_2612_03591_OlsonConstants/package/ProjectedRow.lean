/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FieldOlson
public import Restricted
public import Support

/-!
# Counting one paired row over an odd prime subgroup

A marked choice with a unique sum uses one more available residue than
an alternative count. The shift of the target may depend on the count.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Projection

open Finset
open Grid Support

variable {p : ℕ} [Fact p.Prime]

/-- Counting the kernel sums and the restricted row in one fibre. -/
theorem single_row (h2 : (2 : ZMod p) ≠ 0) (P B R : Finset (ZMod p))
    (hr : R ⊆ B) (r : ℕ) (hb : r ≤ B.card) (z : ZMod p)
    (hz : r = R.card → z = ∑ i ∈ R, i) (hp : IsZeroSumFree P)
    (hu : ∀ S ⊆ P, ∀ T ⊆ B, T.card = r →
      (∑ i ∈ S, i) + (∑ i ∈ T, i) = z → S = ∅ ∧ T = R) :
    P.card * (P.card+1) + 2*r*(B.card-r) + (if r = R.card then 2 else 4) ≤ 2*p := by
  let X := sums P id
  let Y := (restricted B r).image fun t => z-t
  have hc : Y.card = (restricted B r).card :=
    card_image_of_injective _ (show Function.Injective (fun t => z-t) from
      fun _ _ h => sub_right_inj.mp h)
  have hx : 0 ∈ X := zero_mem_sums _ _
  have lx : P.card * (P.card+1) ≤ 2*(X.card-1) := by
    rw [← card_erase_of_mem hx]
    apply Bounds.field_sum_count h2 (notMem_erase _ _)
    intro S hs hn
    exact mem_erase.mpr ⟨hp S hs hn,mem_sums.mpr ⟨_,hs,rfl⟩⟩
  have px : 0 < X.card := card_pos.mpr ⟨0,hx⟩
  have one {x} (hi : x ∈ X ∩ Y) : x = 0 ∧ r = R.card := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    obtain ⟨S,hS,rfl⟩ := mem_sums.mp h₁
    obtain ⟨_,hy,hh⟩ := mem_image.mp h₂
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
    have he : (∑ i ∈ S, i) + (∑ i ∈ T, i) = z := eq_sub_iff_add_eq.mp hh.symm
    obtain ⟨rfl,rfl⟩ := hu S hS T ht hc he
    exact ⟨sum_empty,hc.symm⟩
  have bound : (X ∪ Y).card ≤ p := by simpa [ZMod.card] using card_le_univ (X ∪ Y)
  have hs := card_union_add_card_inter X Y
  by_cases he : r = R.card
  · have hi : X ∩ Y ⊆ {0} := fun _ h => mem_singleton.mpr (one h).1
    have hlim : (X ∩ Y).card ≤ 1 := (card_le_card hi).trans (by simp)
    have hmark (T : Finset (ZMod p)) (ht : T ⊆ B) (hl : T.card = R.card)
        (heq : (∑ i ∈ T, i) = ∑ i ∈ R, i) : T = R :=
      (hu ∅ (empty_subset _) T ht (hl.trans he.symm)
        (by rw [sum_empty,zero_add,heq,hz he])).2
    have hL : r*(B.card-r) < Y.card := by rw [hc,he]; exact restricted_marked _ _ hr hmark
    rw [ite_eq_left he, mul_assoc 2]
    omega
  · have hi : (X ∩ Y).card = 0 := card_eq_zero.mpr
      (not_nonempty_iff_eq_empty.mp fun ⟨_,h⟩ => he (one h).2)
    have hL := restricted_card B r hb
    rw [ite_eq_right he,mul_assoc 2]
    omega

private theorem near_third (b t : ℕ) (ht : t ≤ b) :
    ∃ r ≤ b, r ≡ t [MOD 3] ∧ 2*r ≤ b+3 ∧ b ≤ 2*r+3 ∧
      (r=t → 2*r ≤ b+2 ∧ b ≤ 2*r+2) := by
  by_cases h : 2*t ≤ b
  · refine ⟨t+3*((b-2*t+3)/6),?_,?_,?_,?_,?_⟩ <;> first | omega | (unfold Nat.ModEq; omega)
  · refine ⟨t-3*((2*t-b+3)/6),?_,?_,?_,?_,?_⟩ <;> first | omega | (unfold Nat.ModEq; omega)

/-- The integer consequences of the count bounds at a quotient of order three. -/
theorem third_triangle (a b t p : ℕ) (ht : t ≤ b)
    (h : ∀ r ≤ b, r ≡ t [MOD 3] →
      a*(a+1) + 2*r*(b-r) + (if r=t then 2 else 4) ≤ 2*p) :
    (a+b)*(a+b+1) ≤ 6*p+2 := by
  obtain ⟨r,hr,he,ha,hb,hm⟩ := near_third b t ht
  have hs := h r hr he
  by_cases hx : r=t
  · rw [ite_eq_left hx] at hs
    obtain ⟨h₁,h₂⟩ := hm hx
    zify [hr] at hs h₁ h₂ ⊢
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
      sq_nonneg (2*(a : ℤ)-b+1)]
  · rw [ite_eq_right hx] at hs
    zify [hr] at hs ha hb ⊢
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      sq_nonneg (2*(a : ℤ)-b+1)]

theorem third_square (a b t p : ℕ) (hp : 0 < p) (ht : t ≤ b)
    (h : ∀ r ≤ b, r ≡ t [MOD 3] →
      a*(a+1) + 2*r*(b-r) + (if r=t then 2 else 4) ≤ 2*p) :
    (a+b)*(a+b) < 6*p := by
  have ht' := third_triangle a b t p ht h
  by_cases hz : a+b ≤ 2
  · nlinarith
  · nlinarith

#print axioms single_row
#print axioms near_third
#print axioms third_triangle
#print axioms third_square

end Arxiv.«2612.03591».Projection
