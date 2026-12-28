/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FieldOlson

/-!
# Abstract groups covered by finite fields

Transfer along an additive isomorphism, including the order-only cases
of an odd prime and twice an odd prime.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem free_transport [DecidableEq H] (e : G ≃+ H) {A : Finset G}
    (h : IsZeroSumFree A) : IsZeroSumFree (A.image e) := by
  classical
  intro S hs hn hz
  have hm : S.image e.symm ⊆ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hs hx)
    simpa using ha
  apply h _ hm (hn.image _)
  rw [sum_image e.symm.injective.injOn, ← map_sum, hz, map_zero]

variable [Fintype G] [Fintype H]

/-- Both statements are invariant under identifying the group by an additive equivalence. -/
theorem both_transport (e : G ≃+ H)
    (hh : (∀ A : Finset H, Real.sqrt (2 * Fintype.card H) ≤ A.card → ¬ IsZeroSumFree A) ∧
      olsonConstant H ≤ olsonConstant (ZMod (Fintype.card H))) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  classical
  have he := Fintype.card_congr e.toEquiv
  constructor
  · intro A ha hf
    apply hh.1 _ _ (free_transport e hf)
    simpa only [card_image_of_injective _ e.injective, ← he] using ha
  · refine Nat.sInf_le fun A ha hf => ?_
    have h := (lt_olsonConstant_of_isZeroSumFree (free_transport e hf)).trans_le hh.2
    rw [card_image_of_injective _ e.injective] at h
    rw [he] at ha
    exact h.ne ha

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
private theorem char_not_two {K : Type*} [Field K] [CharP K p] (hp : 2 < p) :
    (2 : K) ≠ 0 := by
  rw [← Nat.cast_ofNat (R := K) (n := 2)]
  exact (CharP.cast_eq_zero_iff K p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)

private theorem both_vector_space [Nontrivial G] [Module (ZMod p) G] (hp : 2 < p) :
    ((∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G))) ∧
    ((∀ A : Finset (ZMod 2 × G), Real.sqrt (2 * Fintype.card (ZMod 2 × G)) ≤ A.card →
        ¬ IsZeroSumFree A) ∧
      olsonConstant (ZMod 2 × G) ≤ olsonConstant (ZMod (Fintype.card (ZMod 2 × G)))) := by
  let r := Module.finrank (ZMod p) G
  have hr : r ≠ 0 := by
    intro he
    have hc : Fintype.card G = Fintype.card (ZMod p) ^ r := Module.card_eq_pow_finrank
    rw [he, pow_zero] at hc
    exact (Fintype.one_lt_card (α := G)).ne hc.symm
  let K := GaloisField p r
  let : Fintype K := Fintype.ofFinite K
  have he : Module.finrank (ZMod p) G = Module.finrank (ZMod p) K :=
    (GaloisField.finrank p hr).symm
  let e₀ : G ≃ₗ[ZMod p] K := LinearEquiv.ofFinrankEq (R := ZMod p) G K he
  let e : G ≃+ K := e₀.toAddEquiv
  have ht : (2 : K) ≠ 0 := char_not_two p hp
  exact ⟨both_transport e (both_field ht),
    both_transport ((AddEquiv.refl (ZMod 2)).prodCongr e) (both_binary_field ht)⟩

/-- A finite nonzero group annihilated by an odd prime, and its product
with a group of order two, satisfy both target statements. -/
theorem both_odd_torsion [Nontrivial G] (hp : 2 < p) (hk : ∀ x : G, p • x = 0) :
    ((∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G))) ∧
    ((∀ A : Finset (ZMod 2 × G), Real.sqrt (2 * Fintype.card (ZMod 2 × G)) ≤ A.card →
        ¬ IsZeroSumFree A) ∧
      olsonConstant (ZMod 2 × G) ≤ olsonConstant (ZMod (Fintype.card (ZMod 2 × G)))) := by
  let : Module (ZMod p) G := AddCommGroup.zmodModule hk
  exact both_vector_space p hp

theorem both_prime_order (hp : 2 < p) (hc : Fintype.card G = p) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  let : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (both_odd_torsion p hp (fun x : G => by rw [← hc]; exact card_nsmul_eq_zero)).1

theorem both_twice_prime_order (hp : 2 < p) (hc : Fintype.card G = 2*p) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  have hprime : p.Prime := Fact.out
  have hcop : Nat.Coprime 2 p := (hprime.odd_of_ne_two (by omega)).coprime_two_left
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 2 (G := G)
    (by rw [hc]; exact dvd_mul_right _ _)
  obtain ⟨y,hy⟩ := exists_prime_addOrderOf_dvd_card p (G := G)
    (by rw [hc]; exact dvd_mul_left _ _)
  have ho : (addOrderOf x).Coprime (addOrderOf y) := by rwa [hx,hy]
  have he : Nat.card G = 2*p := by rwa [Nat.card_eq_fintype_card]
  have hcyc : IsAddCyclic G :=
    isAddCyclic_of_addOrderOf_eq_card (x+y) (by
      rw [(AddCommute.all x y).addOrderOf_add_eq_mul_addOrderOf_of_coprime ho,hx,hy,he])
  have equiv : Nonempty (G ≃+ ZMod (Nat.card G)) := ⟨(zmodAddCyclicAddEquiv hcyc).symm⟩
  rw [he] at equiv
  let e := (Classical.choice equiv).trans (ZMod.chineseRemainder hcop).toAddEquiv
  exact both_transport e (both_binary_field (K := ZMod p) (char_not_two p hp))

#print axioms free_transport
#print axioms both_transport
#print axioms char_not_two
#print axioms both_vector_space
#print axioms both_odd_torsion
#print axioms both_prime_order
#print axioms both_twice_prime_order

end Arxiv.«2612.03591».Bounds
