/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Restricted

/-!
# Comparing a fibre of subset sums with one prescribed-count row
-/
@[expose] public section

namespace Arxiv.«2612.03591».Projection

open Finset Grid

variable {p : ℕ} [Fact p.Prime]

theorem fibre_capacity (X B R : Finset (ZMod p)) (hr : R ⊆ B) (r : ℕ) (hb : r ≤ B.card)
    (hx : 0 < X.card) (h0 : r = R.card → 0 ∈ X)
    (hu : ∀ x ∈ X, ∀ U ⊆ B, U.card = r →
      x + (∑ j ∈ U, j) = ∑ j ∈ R, j → x = 0 ∧ U = R) :
    X.card + r*(B.card-r) + (if r=R.card then 0 else 1) ≤ p := by
  let z := ∑ j ∈ R, j
  let Y := (restricted B r).image fun t => z-t
  have hc : Y.card = (restricted B r).card :=
    card_image_of_injective _ (show Function.Injective (fun t => z-t) from
      fun _ _ h => sub_right_inj.mp h)
  have one {x} (hi : x ∈ X ∩ Y) : x = 0 ∧ r = R.card := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    obtain ⟨_,hy,hh⟩ := mem_image.mp h₂
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hy
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hU
    obtain ⟨he,hUR⟩ := hu x h₁ U ht hc (eq_sub_iff_add_eq.mp hh.symm)
    exact ⟨he,hc.symm.trans (congrArg card hUR)⟩
  have bound : (X ∪ Y).card ≤ p := by simpa [ZMod.card] using card_le_univ (X ∪ Y)
  have hs := card_union_add_card_inter X Y
  by_cases he : r = R.card
  · have hi : X ∩ Y ⊆ {0} := fun _ h => mem_singleton.mpr (one h).1
    have hlim : (X ∩ Y).card ≤ 1 := (card_le_card hi).trans (by simp)
    have hmark (U : Finset (ZMod p)) (hU : U ⊆ B) (hl : U.card = R.card)
        (heq : (∑ i ∈ U, i) = ∑ i ∈ R, i) : U = R :=
      (hu 0 (h0 he) U hU (hl.trans he.symm) (by rw [zero_add,heq])).2
    have hL : r*(B.card-r) < Y.card := by rw [hc,he]; exact restricted_marked _ _ hr hmark
    rw [ite_eq_left he]
    omega
  · have hi : (X ∩ Y).card = 0 := card_eq_zero.mpr
      (not_nonempty_iff_eq_empty.mp fun ⟨_,h⟩ => he (one h).2)
    have hL := restricted_card B r hb
    rw [ite_eq_right he]
    omega

theorem toggle_count {r t : ℕ} (h : r ≡ t [MOD 2]) :
    (if r ≡ t [MOD 4] then (0 : ZMod 4) else 2) + r • (1 : ZMod 4) = t • (1 : ZMod 4) := by
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  by_cases he : r ≡ t [MOD 4]
  · rw [ite_eq_left he,zero_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ 4).mpr he
  · rw [ite_eq_right he,← Nat.cast_ofNat (R := ZMod 4) (n := 2),← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff _ _ 4).mpr
    unfold Nat.ModEq at *
    change (2 + r) % 4 = t % 4
    omega

#print axioms fibre_capacity
#print axioms toggle_count

end Arxiv.«2612.03591».Projection
