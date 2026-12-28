/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TwoLargest

/-!
# Rounding the average to find two or three dense rows
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

theorem rounded_counts (I : Finset ℤ) (g : ℤ → ℕ) {h : ℕ} (many : 2 ≤ I.card)
    (nontrivial : 2 ≤ h)
    (size : I.card*(h/2)+1+h%2 < ∑ z ∈ I, g z) :
    ∃ v ∈ I, ∃ w ∈ I, v ≠ w ∧
      (h+2 ≤ g v+g w ∨ h%2 = 1 ∧ g v+g w = h+1 ∧
        ∃ z ∈ I, z ≠ v ∧ z ≠ w ∧ 2 ≤ g z) := by
  obtain ⟨v,hv,top⟩ := I.exists_max_image g (card_pos.mp (by omega))
  have eq := card_erase_add_one hv
  obtain ⟨w,hw,high⟩ := (I.erase v).exists_max_image g (card_pos.mp (by omega))
  have wv := (mem_erase.mp hw).1
  have wi := (mem_erase.mp hw).2
  refine ⟨v,hv,w,wi,wv.symm,?_⟩
  by_cases big : h+2 ≤ g v+g w
  · exact Or.inl big
  have gvw := top _ wi
  let J := (I.erase v).erase w
  have er : J.card+1 = (I.erase v).card := card_erase_add_one hw
  have total : (∑ i ∈ J, g i)+g w+g v = ∑ i ∈ I, g i := by
    unfold J
    rw [sum_erase_add _ _ hw,sum_erase_add _ _ hv]
  have room : h/2 < g w := by
    by_contra! le
    have up := sum_le_sum (s := J) (g := fun _ => h/2)
      (fun i hi => (high i (mem_erase.mp hi).2).trans le)
    rw [sum_const,smul_eq_mul] at up
    have mul : I.card*(h/2) = J.card*(h/2)+2*(h/2) := by
      rw [show I.card = J.card+2 by omega,add_mul]
    omega
  right
  refine ⟨by omega,by omega,?_⟩
  by_contra! no
  have up : ∑ i ∈ J, g i ≤ ∑ _i ∈ J, 1 := by
    apply sum_le_sum
    intro i hi
    obtain ⟨iw,iv'⟩ := mem_erase.mp hi
    obtain ⟨iv,ii⟩ := mem_erase.mp iv'
    have := no i ii iv iw
    omega
  rw [sum_const,smul_eq_mul,mul_one] at up
  have mul := Nat.mul_le_mul_left J.card (show 1 ≤ h/2 by omega)
  rw [mul_one] at mul
  rw [show I.card = J.card+2 by omega,add_mul] at size
  omega

#print axioms rounded_counts

end Arxiv.«2612.03591».Threshold
