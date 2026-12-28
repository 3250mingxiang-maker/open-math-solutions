/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ParityOlson

/-!
# Small binary ranks

The arbitrary-rank slope estimate proves both Olson statements in rank
two, and in rank three when the field order is not a square.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Parity

open Finset

private theorem near (m v : ℕ) (hv : 0 < v) :
    ∃ e : ℕ, 4*(m*m + v*v*(e*e)) ≤ 8*v*e*m + v*v := by
  let e := (2*m+v)/(2*v)
  have h : (2*m+v) % (2*v) < 2*v := Nat.mod_lt _ (by omega)
  have he : (2*m+v) % (2*v) + 2*v*e = 2*m+v := Nat.mod_add_div _ _
  let r := (2*m+v) % (2*v)
  have hid : 2*m + v = r + 2*v*e := he.symm
  have hr : r*r ≤ r*(2*v) := Nat.mul_le_mul_left r h.le
  refine ⟨e,?_⟩
  have hsq : (2*m + v)*(2*m + v) = (r + 2*v*e)*(r + 2*v*e) := by rw [hid]
  nlinarith [congrArg (fun z => z*(2*v + 4*v*e)) hid]

theorem from_slopes {m v q : ℕ} (hv : 0 < v) (hq : 0 < q)
    (hs : ∀ e : ℕ, 2*e*m ≤ v*(e*e)+2*(q-1)) :
    4*(m*m)+8*v ≤ 8*v*q + v*v := by
  obtain ⟨e,he⟩ := near m v hv
  have hh := Nat.mul_le_mul_left (4*v) (hs e)
  have heq : v*(q-1)+v = v*q := by rw [← Nat.mul_succ, show (q-1).succ = q by omega]
  nlinarith

private theorem eight_strict {m q : ℕ} (hn : ¬ IsSquare q) (hm : m*m ≤ 16*q) :
    m*m < 16*q := by
  by_contra! h
  have he : m*m = 16*q := le_antisymm hm h
  have h4 : m%4=0 := by
    have hp := congrArg (· % 16) he
    have hq : m*m%16 = 0 := hp.trans (by simp)
    rw [Nat.mul_mod] at hq
    have hr : m%16 < 16 := Nat.mod_lt _ (by decide)
    have heven : ∀ t : ℕ, t < 16 → t*t%16 = 0 → t%4=0 := by
      intro t ht
      interval_cases t <;> decide
    have := heven (m%16) hr hq
    omega
  apply hn
  refine ⟨m/4,?_⟩
  have hc : 4*(m/4) = m := by omega
  rw [← hc] at he
  nlinarith

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [Fintype K]

theorem small_square (h2 : (2 : K) ≠ 0) (h :
    Fintype.card (V I) = 4 ∨ (Fintype.card (V I) = 8 ∧ ¬ IsSquare (Fintype.card K)))
    {A : Finset (V I × K)} (hf : IsZeroSumFree A) :
    A.card * A.card < 2 * Fintype.card (V I × K) := by
  classical
  have hh := from_slopes Fintype.card_pos Fintype.card_pos (field_slope h2 hf)
  rw [Fintype.card_prod]
  rcases h with hv | ⟨hv,hq⟩
  · rw [hv] at hh ⊢
    omega
  · rw [hv] at hh ⊢
    have h' : A.card*A.card < 16 * Fintype.card K := eight_strict hq (by omega)
    omega

theorem both_small (h2 : (2 : K) ≠ 0) (h :
    Fintype.card (V I) = 4 ∨ (Fintype.card (V I) = 8 ∧ ¬ IsSquare (Fintype.card K))) :
    (∀ A : Finset (V I × K), Real.sqrt (2 * Fintype.card (V I × K)) ≤ A.card →
      ¬ IsZeroSumFree A) ∧
    olsonConstant (V I × K) ≤ olsonConstant (ZMod (Fintype.card (V I × K))) := by
  have he : Even (Fintype.card (V I × K)) := by
    rw [Fintype.card_prod]
    apply Even.mul_right
    rcases h with hv | ⟨hv,_⟩ <;> rw [hv] <;> decide
  suffices her : ∀ A : Finset (V I × K),
      Real.sqrt (2 * Fintype.card (V I × K)) ≤ A.card → ¬ IsZeroSumFree A from
    ⟨her,Bounds.subocz_of_erdos_even he her⟩
  intro A hA hf
  have hr : (A.card : ℝ) * A.card < 2 * (Fintype.card (V I × K) : ℝ) := by
    exact_mod_cast small_square h2 h hf
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) * Fintype.card (V I × K) by positivity),
    Real.sqrt_nonneg ((2 : ℝ) * Fintype.card (V I × K))]

theorem both_rank_two (h2 : (2 : K) ≠ 0) :
    (∀ A : Finset (V (Fin 2) × K), Real.sqrt (2 * Fintype.card (V (Fin 2) × K)) ≤ A.card →
      ¬ IsZeroSumFree A) ∧ olsonConstant (V (Fin 2) × K) ≤
        olsonConstant (ZMod (Fintype.card (V (Fin 2) × K))) := by
  apply both_small h2
  exact Or.inl (by simp [V,ZMod.card])

theorem both_rank_three_prime {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (∀ A : Finset (V (Fin 3) × ZMod p),
      Real.sqrt (2 * Fintype.card (V (Fin 3) × ZMod p)) ≤ A.card → ¬ IsZeroSumFree A) ∧
      olsonConstant (V (Fin 3) × ZMod p) ≤
        olsonConstant (ZMod (Fintype.card (V (Fin 3) × ZMod p))) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2)]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  apply both_small h2
  refine Or.inr ⟨by simp [V,ZMod.card],?_⟩
  rw [ZMod.card]
  exact (Nat.prime_iff.mp (Fact.out : Nat.Prime p)).not_isSquare

#print axioms near
#print axioms from_slopes
#print axioms eight_strict
#print axioms small_square
#print axioms both_small
#print axioms both_rank_two
#print axioms both_rank_three_prime

end Arxiv.«2612.03591».Parity
