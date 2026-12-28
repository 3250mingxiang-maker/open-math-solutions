/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Initial
public import Split
public import Triple

/-!
# Exact exclusions using the prime-order and square bounds
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Finset Bounds

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem target_prime (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (hc : Fintype.card G = p) :
    TargetExcluded G := by
  classical
  have cy : IsAddCyclic G := isAddCyclic_of_prime_card (p := p)
    (by rwa [Nat.card_eq_fintype_card])
  have he : Nonempty (ZMod (Nat.card G) ≃+ G) := ⟨zmodAddCyclicAddEquiv cy⟩
  rw [Nat.card_eq_fintype_card,hc] at he
  obtain ⟨e⟩ := he
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2)]
    exact (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  intro A ha hf
  have ht := field_triangle h2 (free_transport e.symm hf)
  rw [card_image_of_injective _ e.symm.injective,ZMod.card] at ht
  have h : A.card ≤ candidate p :=
    (covered_iff_candidate hp).mp (.inr (.inl (by omega)))
  simp [target,cy,hc] at ha
  omega

theorem target_square {n : ℕ} (hn : Fintype.card G = n)
    (lo : 25 < n) (hi : n < 75)
    (cut : 2*n ≤ (candidate n+1)*(candidate n+1))
    (er : ∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) :
    TargetExcluded G := by
  have no : ¬ Special (Fintype.card G) := by
    rintro ⟨_,s,hs,eq⟩
    rw [hn] at eq
    have : 2 ≤ s := by
      by_contra! bad
      rw [show s=1 by omega] at eq
      omega
    nlinarith
  intro A size
  unfold target at size
  rw [ite_eq_right (fun a => no a.1),hn] at size
  apply er
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [sq,hn,size]
  exact_mod_cast cut

theorem target_twice (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hc : Fintype.card G = 2*p) (lo : 25 < 2*p) (hi : 2*p < 75) :
    TargetExcluded G := by
  apply target_square hc lo hi _ (both_twice_prime_order p hp hc).1
  by_contra! lt
  have covered : CoveredSize (2*p) (candidate (2*p)+1) := .inl ⟨even_two_mul _,lt⟩
  have := (covered_iff_candidate (by omega)).mp covered
  omega

#print axioms target_prime
#print axioms target_square
#print axioms target_twice

end Arxiv.«2612.03591».Exhaust
