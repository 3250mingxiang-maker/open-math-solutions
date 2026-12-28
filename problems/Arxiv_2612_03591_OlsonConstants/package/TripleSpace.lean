/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Depth

/-!
# A first row at height one suffices for larger kernels
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {h m u r d t : ℕ}

set_option maxHeartbeats 1200000

theorem trip_depth (hm : 300 ≤ m) (high : 24 ≤ h) (wide : 2 ≤ u)
    (deep : m ≤ 2*(u*h)+3*h) (maxi : h*d ≤ 7*m)
    (used : u*h ≤ h/2+4+r+10) : d ≤ r+1 := by
  have h₁ : m ≤ 2*r+4*h+28 := by omega
  by_cases small : h ≤ 42
  · have h₂ : 4*h*h+26*h+14*m ≤ m*h := by
      have lo := Nat.mul_le_mul_right (h-14) hm
      have hi := Nat.mul_le_mul_left (h-24) small
      have hl := Nat.sub_add_cancel (show 14 ≤ h by omega)
      have hu := Nat.sub_add_cancel high
      nlinarith [congrArg (fun t => m*t) hl,congrArg (fun t => t*h) hu]
    apply le_of_mul_le_mul_left _ (show 0 < h by omega)
    nlinarith [Nat.mul_le_mul_right h h₁]
  by_cases large : 7*h ≤ m
  · have h₂ : 4*h*h+26*h+14*m ≤ m*h := by
      have lo := Nat.mul_le_mul_right (h-14) large
      have hl := Nat.sub_add_cancel (show 14 ≤ h by omega)
      nlinarith [congrArg (fun t => m*t) hl,congrArg (fun t => h*t) hl]
    apply le_of_mul_le_mul_left _ (show 0 < h by omega)
    nlinarith [Nat.mul_le_mul_right h h₁]
  · have hd : d ≤ 49 := by
      apply le_of_mul_le_mul_left _ (show 0 < h by omega)
      nlinarith
    have := Nat.mul_le_mul_right h wide
    omega

theorem trip_overflow (high : 24 ≤ h) (late : 3 ≤ d)
    (used : (d-1)*h ≤ h/2+4+r+10) : d ≤ r+1 := by
  have hd : d-1 = d-2+1 := by omega
  have hh := Nat.mul_le_mul_left (d-2) high
  rw [hd,add_mul,one_mul] at used
  omega

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A B S : Finset G} {f : G → G × ℤ} {i : G} {R P J : ℕ}

theorem added_positive (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (sb : S ⊆ B) (ba : B ⊆ A) (row : ∀ i ∈ S, (f i).2 = 1) :
    ((added B f S).card : ℤ) ≤ weight B f - weight S f := by
  have hs : S ⊆ exterior B f := by
    intro j hj
    exact mem_filter.mpr ⟨sb hj,by rw [row _ hj]; decide⟩
  have subtotal : (added B f S).card ≤ ∑ i ∈ added B f S, ht f i := by
    simpa using sum_le_sum (s := added B f S)
      (fun i hi => (show 1 ≤ ht f i from positive_ht _ (mem_sdiff.mp hi).1))
  have eq : (∑ i ∈ added B f S, ht f i) + ∑ i ∈ S, ht f i =
      ∑ i ∈ exterior B f, ht f i := sum_sdiff hs
  have full : weight S f = ((∑ i ∈ S, ht f i : ℕ) : ℤ) :=
    weight_sum (fun i hi => nn i (ba (sb hi)))
  rw [weight_exterior (fun i hi => nn i (ba hi)),full,le_sub_iff_add_le]
  exact_mod_cast (Nat.add_le_add_right subtotal _).trans_eq eq

theorem trip_room (hm : 300 ≤ A.card) (high : 24 ≤ h) (wide : 2 ≤ u)
    (deep : A.card ≤ 2*(u*h)+3*h) (maxi : h*(R+J) ≤ 7*A.card)
    (chart : Chart A f h R P J) (sparse : Dense A f h 1 7) (dense : Dense A f h u 10)
    (nn : ∀ i ∈ A, 0 ≤ (f i).2) (sb : S ⊆ B) (ba : B ⊆ A)
    (row : ∀ i ∈ S, (f i).2 = 1) (num : S.card = h/2+4)
    (next : Next A B f i) : (f i).2 ≤ weight B f-weight S f+1 := by
  let d := ht f i
  let r := (added B f S).card
  have inc : (r : ℤ) ≤ weight B f-weight S f := added_positive nn sb ba row
  have le : (f i).2 ≤ d := by unfold d ht; omega
  suffices d ≤ r+1 by omega
  by_cases tiny : d ≤ 1
  · omega
  by_cases high' : u < d
  · have width : u*h ≤ h/2+4+r+10 := by
      have b : Packing.low (exterior A f) (ht f) u ≤ S.card + r := preceding next high'
      unfold Dense at dense
      omega
    exact trip_depth hm high wide deep ((Nat.mul_le_mul_left h
      (chart_bound chart i next.1)).trans maxi) width
  by_cases two : d = 2
  · have b : Packing.low (exterior A f) (ht f) 1 ≤ S.card + r := preceding next
      (show 1 < d by omega)
    unfold Dense at sparse
    omega
  have b : Packing.low (exterior A f) (ht f) (d-1) ≤ S.card + r :=
    preceding next (show d-1 < d by omega)
  have count := chart_upto chart dense (show d-1 ≤ u by omega)
  exact trip_overflow high (by omega) (by omega)

#print axioms trip_depth
#print axioms trip_overflow
#print axioms added_positive
#print axioms trip_room

end Arxiv.«2612.03591».Threshold
