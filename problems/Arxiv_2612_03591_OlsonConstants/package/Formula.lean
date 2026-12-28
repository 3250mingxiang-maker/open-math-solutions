/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Bridge

/-!
# The candidate cyclic value

Here n is the order, and the formula gives the maximum free size.
The corresponding Olson constant is one greater. We prove the lower
bound unconditionally and state explicitly the input needed for equality.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Finset

def squareCut (n : ℕ) := Nat.sqrt (2*n-1)

def candidate (n : ℕ) : ℕ :=
  if n ≤ 5 then n/2
  else
    let t := squareCut n
    if n%2=0 ∨ t*(t+1)<2*(n+2) ∨ (t%5=2 ∧ t*(t+1)=2*n+6) then t
    else t-1

theorem cut_iff {n k : ℕ} (hn : 0 < n) :
    k ≤ squareCut n ↔ k*k < 2*n := by
  have h₁ : squareCut n * squareCut n ≤ 2*n-1 := Nat.sqrt_le _
  have h₂ : 2*n-1 < (squareCut n+1)*(squareCut n+1) := Nat.lt_succ_sqrt _
  constructor
  · intro h
    have := Nat.mul_le_mul h h
    omega
  · intro h
    by_contra! h'
    have : (squareCut n+1)*(squareCut n+1) ≤ k*k := Nat.mul_le_mul h' h'
    omega

theorem at_cut {n : ℕ} (hn : 7 ≤ n) :
    CoveredSize n (squareCut n) ↔
      n%2=0 ∨ squareCut n*(squareCut n+1)<2*(n+2) ∨
      (squareCut n%5=2 ∧ squareCut n*(squareCut n+1)=2*n+6) := by
  have hcut : 3 ≤ squareCut n := (cut_iff (by omega)).mpr (by omega)
  have hs : squareCut n*squareCut n < 2*n := (cut_iff (by omega)).mp le_rfl
  constructor
  · rintro (⟨he,_⟩|h|⟨s,_,h,hh⟩)
    · exact .inl (Nat.even_iff.mp he)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨by omega,by rw [h]; nlinarith⟩)
  · rintro (he|h|⟨ht,hh⟩)
    · exact .inl ⟨Nat.even_iff.mpr he,hs⟩
    · exact .inr (.inl h)
    · let s := squareCut n/5
      have h : squareCut n = 5*s+2 := by unfold s; omega
      rw [h] at hh
      exact .inr (.inr ⟨s,by omega,h,by nlinarith⟩)

theorem covered_iff_candidate {n k : ℕ} (hn : 7 ≤ n) :
    CoveredSize n k ↔ k ≤ candidate n := by
  classical
  have he : candidate n = if CoveredSize n (squareCut n) then squareCut n else squareCut n-1 := by
    simp only [candidate,ite_eq_right (show ¬n ≤ 5 by omega)]
    exact if_congr (at_cut hn).symm rfl rfl
  rw [he]
  constructor
  · intro h
    have hc := (cut_iff (by omega)).mpr (covered_size_conclusions hn h).1
    split
    · exact hc
    · rename_i h'
      have hne : k ≠ squareCut n := fun e => h' (e ▸ h)
      omega
  · intro h
    have hs : squareCut n*squareCut n < 2*n := (cut_iff (by omega)).mp le_rfl
    have hlow : 3 ≤ squareCut n := (cut_iff (by omega)).mpr (by omega)
    by_cases hl : k < squareCut n
    · have hlt := Nat.mul_le_mul hl.le (show k+1 ≤ squareCut n from hl)
      exact .inr (.inl (by omega))
    · split at h
      · rename_i hc
        rwa [show k = squareCut n by omega]
      · omega

theorem candidate_square {n : ℕ} (hn : 0 < n) :
    candidate n * candidate n < 2*n := by
  by_cases h : n ≤ 5
  · interval_cases n <;> decide
  · apply (cut_iff hn).mp
    simp only [candidate,ite_eq_right h]
    split <;> omega

theorem candidate_lower {n : ℕ} (hn : 0 < n) :
    candidate n < olsonConstant (ZMod n) := by
  by_cases h : 7 ≤ n
  · exact (covered_size_conclusions h ((covered_iff_candidate h).mpr le_rfl)).2
  · have le : n ≤ 6 := by omega
    interval_cases n
    · exact cyclic_lower (by decide)
    · exact cyclic_lower (by decide)
    · exact cyclic_lower (by decide)
    · exact cyclic_lower (by decide)
    · exact cyclic_lower (by decide)
    · exact cyclic_even_lower (m := 3) (candidate_square (n := 6) (by decide))

theorem exact_cyclic {n : ℕ} (hn : 0 < n)
    (upper : ∀ A : Finset (ZMod n), A.card = candidate n+1 → ¬ IsZeroSumFree A) :
    olsonConstant (ZMod n) = candidate n+1 :=
  le_antisymm (Nat.sInf_le upper) (Nat.succ_le_of_lt (candidate_lower hn))

#print axioms cut_iff
#print axioms at_cut
#print axioms covered_iff_candidate
#print axioms candidate_square
#print axioms candidate_lower
#print axioms exact_cyclic

end Arxiv.«2612.03591».Bounds
