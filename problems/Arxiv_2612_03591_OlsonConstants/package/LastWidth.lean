/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FullRows

/-!
# Width at the time of every remaining insertion
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage Packing

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
  {f : G → G × ℤ} {i : G} {h u v m d : ℕ} {W : ℤ}

omit [DecidableEq G] in
theorem weight_mono (nn : ∀ i ∈ B, 0 ≤ (f i).2) (sub : A ⊆ B) :
    weight A f ≤ weight B f := by
  rw [weight_sum nn,weight_sum (fun i hi => nn i (sub hi))]
  exact_mod_cast (sum_le_sum_of_subset sub :
    (∑ i ∈ A, (f i).2.toNat) ≤ ∑ i ∈ B, (f i).2.toNat)

omit [DecidableEq G] in
theorem at_least (data : FullRows A f h u) (nn : ∀ i ∈ B, 0 ≤ (f i).2)
    (next : Next A B f i) (lt : v < ht f i) (le : v ≤ u) :
    (h : ℤ)*v*(v+1) ≤ 2*weight B f := by
  let T := (exterior A f).filter (fun j => ht f j ≤ v)
  have sub : T ⊆ B := by
    intro j hj
    obtain ⟨he,hj⟩ := mem_filter.mp hj
    by_contra miss
    exact (hj.trans_lt lt).not_ge (next.2.2 j (mem_filter.mp he).1 miss)
  have eq : T.card = h*v+0 := (data.full v le).trans (by rw [mul_comm,add_zero])
  have cap (j : ℕ) : (T.filter (fun i => ht f i = j)).card ≤ h :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (data.cap j)
  have cost := Bounds.cheapest_positions T (ht f) h v 0
    (fun j hj => positive_ht j (mem_filter.mp hj).1) cap eq
  rw [mul_zero,add_zero] at cost
  have hl := cost.trans (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset sub))
  rw [weight_sum nn]
  unfold ht at hl
  exact_mod_cast hl

theorem tall_room (hm : 250 ≤ m) (thick : 12*h ≤ m) (pos : 0 < h) (top : h ≤ 29)
    (late : m < 3*((u+1)*h)) (cap : h*d ≤ 7*m)
    (wt : (h : ℤ)*u*(u+1) ≤ 2*W) : (d : ℤ)+5 ≤ W := by
  have hu : m ≤ 4*(h*u) := by nlinarith
  have sq : m*m ≤ 16*h*h*u*u := by nlinarith [Nat.mul_le_mul hu hu]
  have enough : 2*h*(d+5) ≤ h*(h*u*(u+1)) := by
    nlinarith [Nat.mul_le_mul_right m hm]
  have hi : 2*(h : ℤ)*(d+5) ≤ h*((h : ℤ)*u*(u+1)) := by exact_mod_cast enough
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 2*h by omega)
  nlinarith [mul_le_mul_of_nonneg_left wt (Int.natCast_nonneg h)]

omit [DecidableEq G] in
theorem less_late (data : FullRows A f h u) (nn : ∀ i ∈ B, 0 ≤ (f i).2)
    (next : Next A B f i) (big : u < ht f i) :
    (f i).2+5 ≤ weight B f := by
  have w := at_least data nn next big le_rfl
  have small : (ht f i : ℤ)+5 ≤ weight B f := by
    rcases data.width with ⟨large,thick,late,cost⟩|⟨_,cost⟩
    · exact tall_room large thick data.pos data.top late (cost i next.1) w
    have le : 2*((ht f i : ℤ)+5) ≤ (h : ℤ)*u*(u+1) := by exact_mod_cast cost i next.1
    omega
  unfold ht at *
  omega

omit [DecidableEq G] in
theorem less_early (data : FullRows A f h u) (nn : ∀ i ∈ B, 0 ≤ (f i).2)
    (next : Next A B f i) (pos : 0 < (f i).2) (small : ht f i ≤ u) :
    h*((f i).2-1)*(f i).2 ≤ 2*weight B f := by
  have low := at_least data nn next
    (show ht f i - 1 < ht f i by unfold ht; omega) (by omega)
  have he : ((ht f i-1 : ℕ) : ℤ) = (f i).2-1 := by unfold ht; omega
  rwa [he,sub_add_cancel] at low

omit [DecidableEq G] in
theorem room_trivial (data : FullRows A f h u) (nn : ∀ i ∈ B, 0 ≤ (f i).2)
    (next : Next A B f i) (wide : 10 ≤ weight B f) :
    (f i).2 ≤ weight B f-5 := by
  by_cases big : u < ht f i
  · have := less_late data nn next big; omega
  by_cases early : (f i).2 ≤ 5
  · omega
  have lo := less_early data nn next (by omega) (by omega)
  have hh : 1 ≤ (h : ℤ) := by have := data.pos; omega
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ ((f i).2-1)*(f i).2 by
    exact mul_nonneg (by omega) (by omega))]

omit [DecidableEq G] in
theorem room_two (data : FullRows A f h u) (nn : ∀ i ∈ B, 0 ≤ (f i).2)
    (next : Next A B f i) (many : 2 ≤ h) (wide : 2 ≤ weight B f) :
    (f i).2 ≤ weight B f ∧ (3 ≤ weight B f → (f i).2 ≤ weight B f-1) := by
  by_cases big : u < ht f i
  · have := less_late data nn next big; omega
  by_cases early : (f i).2 ≤ 2
  · omega
  have lo := less_early data nn next (by omega) (by omega)
  have hh : 2 ≤ (h : ℤ) := by omega
  have z : (f i).2 + 1 ≤ weight B f := by
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ ((f i).2-1)*(f i).2 by
      exact mul_nonneg (by omega) (by omega))]
  omega

#print axioms weight_mono
#print axioms at_least
#print axioms tall_room
#print axioms less_late
#print axioms less_early
#print axioms room_trivial
#print axioms room_two

end Arxiv.«2612.03591».Threshold
