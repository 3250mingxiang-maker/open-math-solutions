/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Residual

/-!
# The binary rank three case, including fields of square order
-/

@[expose] public section

namespace Arxiv.«2612.03591».Parity

open Finset

variable {p : ℕ} [Fact p.Prime]
variable {G J : Type*} [AddCommGroup G] [Fintype J]

theorem rank_three_bound (hp : (2 : ZMod p) ≠ 0)
    (b : J → G) (a : J → ℕ) (hkill : ∀ j, p ^ a j • b j = 0)
    (hgen : ∀ y, y ∈ AddSubgroup.closure (Set.range b))
    {A : Finset (V3 × G)} (hA : IsZeroSumFree A) :
    A.card ≤ 2 * (∑ i, (p ^ a i - 1)) + 3 := by
  classical
  let e := fun (i : Fin 3) (x : V3 × G) => Cover.sign p (x.1 i)
  have detect (B : Finset (V3 × G)) (hB : B ⊆ A) (hne : B.Nonempty)
      (hz : (∑ x ∈ B, x.2) = 0) : ∃ i, (∏ x ∈ B, e i x) = -1 := by
    have hn : (∑ x ∈ B, x.1) ≠ 0 := by
      intro ho
      apply hA B hB hne
      apply Prod.ext
      · exact (map_sum (AddMonoidHom.fst V3 G) (fun x => x) B).trans ho
      · exact (map_sum (AddMonoidHom.snd V3 G) (fun x => x) B).trans hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    refine ⟨i, ?_⟩
    have ht : ∑ x ∈ B, x.1 i ≠ 0 := by simpa using hi
    unfold e
    rw [Cover.sign_sum]
    simp [Cover.sign,ht]
  obtain ⟨z,hz⟩ := rank_three_signs hp A
  obtain ⟨t,ht⟩ := Cover.distance_bound hp A Prod.snd e detect b a hkill
    (fun x _ => hgen x.2) z
  change countNeg A z t ≤ _ at ht
  exact (hz t).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)

variable [Fintype G]

private theorem with_basis (hp : 2 < p) [Module (ZMod p) G]
    {A : Finset (V3 × G)} (hf : IsZeroSumFree A) :
    A.card ≤ 2 * (Module.finrank (ZMod p) G * (p-1)) + 3 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2)]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  let B := Module.finBasis (ZMod p) G
  have hk (j) : p ^ 1 • B j = 0 := by
    rw [pow_one,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  have gen (y : G) : y ∈ AddSubgroup.closure (Set.range B) := by
    rw [← B.sum_repr y]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    let z := (B.repr y) i
    have hm : B i ∈ AddSubgroup.closure (Set.range B) :=
      AddSubgroup.subset_closure ⟨i,rfl⟩
    have hv := (AddSubgroup.closure _).nsmul_mem hm z.val
    rwa [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] at hv
  simpa using rank_three_bound h2 B (fun _ => 1) hk gen hf


omit [Fact p.Prime] in
private theorem power_growth (hp : 2 < p) {r : ℕ} (hr : 2 ≤ r) :
    (2 * (r*(p-1)) + 4)^2 ≤ 16*p^r := by
  induction r,hr using Nat.le_induction with
  | base =>
    have he : 2 * (2*(p-1)) + 4 = 4*p := by omega
    rw [he]
    nlinarith
  | succ r hr ih =>
    let u := 2 * (r*(p-1))+4
    have hv : 2 * (r.succ * (p-1))+4 = u + 2*(p-1) := by
      rw [Nat.succ_mul r (p-1)]
      unfold u
      omega
    have hr' : 4*(p-1) ≤ u := by
      have := Nat.mul_le_mul_right (p-1) hr
      unfold u
      omega
    rw [hv,pow_succ p r]
    have hmul := Nat.mul_le_mul (show 3 ≤ p from hp) ih
    change 3 * u^2 ≤ p * _ at hmul
    have hsq := Nat.pow_le_pow_left (show 2*(u+2*(p-1)) ≤ 3*u by omega) 2
    nlinarith only [hmul,hsq,Nat.zero_le (u^2)]

variable {K : Type*} [Field K] [Fintype K]

private theorem high_dimension (hp : 2 < p) [CharP K p]
    (hs : IsSquare (Fintype.card K))
    {A : Finset (V3 × K)} (hf : IsZeroSumFree A) :
    A.card*A.card < 2 * Fintype.card (V3 × K) := by
  have hk (x : K) : p • x = 0 := by rw [nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul]
  let : Module (ZMod p) K := AddCommGroup.zmodModule hk
  let r := Module.finrank (ZMod p) K
  have hc : Fintype.card K = p^r := by
    rw [show Fintype.card K = Fintype.card (ZMod p)^r from Module.card_eq_pow_finrank,
      ZMod.card]
  have hr : 2 ≤ r := by
    by_contra! hr
    interval_cases r
    · have h := Fintype.one_lt_card (α := K)
      simp at hc
      omega
    · rw [hc,pow_one] at hs
      exact (Nat.prime_iff.mp (Fact.out : Nat.Prime p)).not_isSquare hs
  have hb : A.card < 2 * (r*(p-1))+4 := by
    have := with_basis hp hf
    unfold r
    omega
  rw [Fintype.card_prod,hc,show Fintype.card V3 = 8 by simp [V3,V,ZMod.card],← mul_assoc,
    ← pow_two]
  exact (Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)).trans_le (power_growth hp hr)

theorem rank_three_square (h2 : (2 : K) ≠ 0) {A : Finset (V3 × K)}
    (hf : IsZeroSumFree A) : A.card*A.card < 2 * Fintype.card (V3 × K) := by
  by_cases hs : IsSquare (Fintype.card K)
  · obtain ⟨p,hp,n,prime,_⟩ := FiniteField.card' K
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h2 (by simpa using CharP.cast_eq_zero K 2)
    let : Fact p.Prime := ⟨prime⟩
    exact high_dimension (p := p) (lt_of_le_of_ne prime.two_le hp2.symm) hs hf
  · exact small_square h2 (Or.inr ⟨by simp [V,ZMod.card],hs⟩) hf

theorem both_rank_three (h2 : (2 : K) ≠ 0) :
    (∀ A : Finset (V3 × K), Real.sqrt (2 * Fintype.card (V3 × K)) ≤ A.card →
      ¬ IsZeroSumFree A) ∧
    olsonConstant (V3 × K) ≤ olsonConstant (ZMod (Fintype.card (V3 × K))) := by
  have he : Even (Fintype.card (V3 × K)) := by
    rw [Fintype.card_prod,show Fintype.card V3 = 8 by simp [V3,V,ZMod.card]]
    exact Even.mul_right (by decide : Even (8 : ℕ)) _
  suffices her : ∀ A : Finset (V3 × K),
      Real.sqrt (2 * Fintype.card (V3 × K)) ≤ A.card → ¬ IsZeroSumFree A from
    ⟨her,Bounds.subocz_of_erdos_even he her⟩
  intro A hA hf
  have hr : (A.card : ℝ) * A.card < 2 * (Fintype.card (V3 × K) : ℝ) := by
    exact_mod_cast rank_three_square h2 hf
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) * Fintype.card (V3 × K) by positivity),
    Real.sqrt_nonneg ((2 : ℝ) * Fintype.card (V3 × K))]

#print axioms rank_three_bound
#print axioms with_basis
#print axioms power_growth
#print axioms high_dimension
#print axioms rank_three_square
#print axioms both_rank_three

end Arxiv.«2612.03591».Parity
