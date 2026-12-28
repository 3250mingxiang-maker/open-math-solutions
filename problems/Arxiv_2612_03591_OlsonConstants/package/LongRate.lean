/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FifthSupport

/-!
# An integral loss using many radii of the signed directions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bracket

open Finset Support Growth Fifth

variable {j x v b d k c : ℕ}

def many (b x v : ℕ) : ℕ :=
  let j := (2*b-x+v-1)/v
  (v*j+(2*j+1))/(2*j+2)

theorem many_le (pos : 0 < v) (hit : 2*b ≤ x+j*v)
    (rate : v*j ≤ 2*d*(j+1)) : many b x v ≤ d := by
  let k := (2*b-x+v-1)/v
  have hk : k ≤ j := by
    apply Nat.le_of_lt_succ
    unfold k
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul j v]
    omega
  have h : v*k ≤ 2*d*(k+1) := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < j+1)
    nlinarith only [Nat.mul_le_mul_right (k+1) rate,Nat.mul_le_mul_left v hk]
  apply Nat.le_of_lt_succ
  change (v*k+(2*k+1))/(2*k+2) < d+1
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  nlinarith

theorem many_required (hb : 0 < b) (hx : v+1 ≤ x) (hv : 2*x ≤ 3*v) (hp : 0 < v) :
    many b x v ≤ required b x v := by
  obtain ⟨j,h,r⟩ := loss_fraction hb hx hv hp
  exact many_le hp h r

def slots (c : ℕ) : ℕ := (c-1+500)/20

theorem slots_bound (le : k*k ≤ 5*(c-1)) : k ≤ slots c := by
  have h : 100*k ≤ k*k+2500 := by
    zify
    nlinarith [sq_nonneg ((k : ℤ)-50)]
  unfold slots
  omega

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem bounded_slots (hf : IsZeroSumFree C) (H : Finset G) (hz : 0 ∈ H)
    (hs : Subclosed H) (lt : H.card < C.card) :
    (C ∩ H).card ≤ slots C.card := by
  let L := subgroup H hz hs
  have sub : ((C ∩ H : Finset G) : Set G) ⊆ L := fun _ hx => (mem_inter.mp hx).2
  have small : sums (C ∩ H) id ⊆ H := fun _ h => sum_in_group L sub h
  have lo := support_fifth (C := C ∩ H) (fun _ h => hf _ (h.trans inter_subset_left))
  have t := card_le_card small
  exact slots_bound (by omega)

#print axioms many_le
#print axioms many_required
#print axioms slots_bound
#print axioms bounded_slots

end Arxiv.«2612.03591».Bracket
