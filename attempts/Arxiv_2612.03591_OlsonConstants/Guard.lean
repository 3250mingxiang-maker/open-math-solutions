/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rate

/-!
# Generation and subgroup bounds throughout the large-size chain
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth

variable {m i t : ℕ}

theorem square_exponential (hi : 20 ≤ i) : (50*(i+1))^2 ≤ 2^(i+1) := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ _ (i+1)]
    nlinarith [Nat.mul_le_mul hi hi]

theorem involution_limit (hm : 1000 ≤ m) (hi : 2^i ≤ m*m) : i ≤ m/50 := by
  by_contra! h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show m/50+1 ≤ i by omega)
  have hq := square_exponential (i := m/50) (by omega)
  have hh : m < 50*(m/50+1) := by omega
  have hr := Nat.pow_lt_pow_left hh (show 2 ≠ 0 by decide)
  nlinarith

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G}

/-- The second inequality bounds how much support can be lost before
reaching a prescribed size near three quarters of m. It allows for a
constant deficit in *both* support bounds. -/
structure Prior (G : Type*) [AddCommGroup G] [DecidableEq G] (m t : ℕ) : Prop where
  basic : ∀ B : Finset G, IsZeroSumFree B → B.card*B.card ≤ 5*(sums B id).card
  gap : ∀ B : Finset G, 3*m < 4*(B.card+1) → B.card < m → IsZeroSumFree B →
    1000*t+505*B.card*B.card ≤ 505*m*m+500*m+1000*(sums B id).card

theorem Prior.weaken {w : ℕ} (p : Prior G m t) (le : w ≤ t) : Prior G m w := by
  refine ⟨p.basic,fun B h e hf => ?_⟩
  have := p.gap B h e hf
  omega

theorem tenth_capacity (hm : 1000 ≤ m) (prior : Prior G m t)
    (hf : IsZeroSumFree C) (le : C.card ≤ m)
    (H : Finset G) (hz : 0 ∈ H) (hs : Subclosed H) (lt : H.card < C.card) :
    (C ∩ H).card ≤ m/10 := by
  let L := subgroup H hz hs
  have sub : ((C ∩ H : Finset G) : Set G) ⊆ L := fun _ hx => (mem_inter.mp hx).2
  have small : sums (C ∩ H) id ⊆ H := fun _ h => sum_in_group L sub h
  have hi := card_le_card small
  by_contra! h
  have lo := prior.basic (C ∩ H) (fun _ h => hf _ (h.trans inter_subset_left))
  have hh := Nat.mul_le_mul_right m hm
  have hx : m ≤ 10*(C ∩ H).card := by omega
  have hu : (C ∩ H).card * (C ∩ H).card ≤ 5*m := by omega
  nlinarith [Nat.mul_le_mul hx hx]

theorem few_involutions (hm : 1000 ≤ m) (hf : IsZeroSumFree C)
    (size : 2*(sums C id).card ≤ m*(m+1)) :
    (involutions C).card ≤ m/50 := by
  have h₁ : 2^(involutions C).card ≤ (sums C id).card :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (involution_budget hf)
  exact involution_limit hm (by nlinarith [Nat.mul_le_mul_right m hm])

theorem previous_size (hm : 1000 ≤ m) (prior : Prior G m t)
    (hf : IsZeroSumFree C) (le : C.card ≤ m) (big : 3*m < 4*C.card)
    {x : G} (hx : x ∈ C) :
    470*C.card*(C.card+1)+800*t < 420*m*m+1600*(sums (C.erase x) id).card := by
  have he := card_erase_of_mem hx
  have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
  have ht := prior.gap (C.erase x) (by omega) (by omega) hf'
  have hsq := prior.basic _ hf'
  have h : (C.erase x).card + 1 = C.card := by omega
  rw [← h]
  nlinarith [Nat.mul_le_mul_right m hm]

theorem retained (hm : 1000 ≤ m) (prior : Prior G m t)
    (hf : IsZeroSumFree C) (le : C.card ≤ m) (big : 3*m < 4*C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (size : 420*m*m+800*(sums C id).card ≤ 470*C.card*(C.card+1)+800*t)
    {x : G} (hx : x ∈ C) :
    AddSubgroup.closure (C.erase x : Set G) = ⊤ := by
  by_contra h
  have hd := proper_halving hx gen h
  have := previous_size hm prior hf le big hx
  omega

theorem enough_space (hm : 1000 ≤ m) (prior : Prior G m t)
    (hf : IsZeroSumFree C) (big : 3*m < 4*C.card) : 8*m+2 ≤ (sums C id).card := by
  have h := prior.basic _ hf
  nlinarith [Nat.mul_le_mul big.le big.le,Nat.mul_le_mul_right m hm]

#print axioms square_exponential
#print axioms involution_limit
#print axioms Prior.weaken
#print axioms tenth_capacity
#print axioms few_involutions
#print axioms previous_size
#print axioms retained
#print axioms enough_space

end Arxiv.«2612.03591».Threshold
