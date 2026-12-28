/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Fourth
public import RankThree

/-!
Split off a prime with multiplicity one. In particular the two statements
at order four times an odd prime need no supplied product decomposition.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Projection

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {p : ℕ} [Fact p.Prime]

theorem split_single_prime {k : ℕ} (hc : Fintype.card G = k*p) (hco : k.Coprime p) :
    ∃ H : AddSubgroup G, Nat.card (G ⧸ H) = k ∧
      Nonempty (G ≃+ ((G ⧸ H) × ZMod p)) := by
  classical
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p (G := G)
    (by rw [hc]; exact dvd_mul_left _ _)
  let H := AddSubgroup.zmultiples x
  have hh : Nat.card H = p := (Nat.card_zmultiples x).trans hx
  have hq : Nat.card (G ⧸ H) = k := by
    have he := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [hh,Nat.card_eq_fintype_card,hc] at he
    exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos he.symm
  let π := QuotientAddGroup.mk' H
  have hk (y : G) : k • y ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff (k • y)).mp
    change π (k • y) = 0
    rw [map_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, ← hq]
    exact addOrderOf_dvd_natCard _
  let f : G →+ ((G ⧸ H) × H) := {
    toFun y := (π y,⟨k • y,hk y⟩)
    map_zero' := Prod.ext (map_zero _) (Subtype.ext (smul_zero _))
    map_add' y z := Prod.ext (map_add _ _ _) (Subtype.ext (smul_add _ _ _)) }
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    have hsub : y ∈ H := (QuotientAddGroup.eq_zero_iff y).mp (congrArg Prod.fst hy)
    have hyk : k • y = 0 := congrArg (fun z : (G ⧸ H) × H => z.2.val) hy
    have hyp : p • (⟨y,hsub⟩ : H) = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ← hh]
      exact addOrderOf_dvd_natCard _
    have hyp' : p • y = 0 := congrArg Subtype.val hyp
    have h1 := Nat.eq_one_of_dvd_coprimes hco
      (addOrderOf_dvd_of_nsmul_eq_zero hyk) (addOrderOf_dvd_of_nsmul_eq_zero hyp')
    have hy1 : (1 : ℕ) • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h1)
    simpa only [one_smul] using hy1
  have hbij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hinj,by rw [Nat.card_prod,hq,hh,Nat.card_eq_fintype_card,hc]⟩
  have he : Nonempty (H ≃+ ZMod (Nat.card H)) :=
    ⟨(zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card hh)).symm⟩
  rw [hh] at he
  obtain ⟨e⟩ := he
  exact ⟨H,hq,⟨(AddEquiv.ofBijective f hbij).trans
    ((AddEquiv.refl (G ⧸ H)).prodCongr e)⟩⟩

private theorem four_cases (hc : Nat.card G = 4) :
    Nonempty (G ≃+ ZMod 4) ∨ Nonempty (G ≃+ Parity.V (Fin 2)) := by
  by_cases h : IsAddCyclic G
  · left
    have he : Nonempty (G ≃+ ZMod (Nat.card G)) := ⟨(zmodAddCyclicAddEquiv h).symm⟩
    rwa [hc] at he
  right
  have kill (x : G) : 2 • x = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
    have hd := addOrderOf_dvd_natCard x
    have hn : addOrderOf x ≠ Nat.card G :=
      fun hx => h (isAddCyclic_of_addOrderOf_eq_card x hx)
    rw [hc] at hd hn
    have le := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases addOrderOf x <;> simp_all
  let : Module (ZMod 2) G := AddCommGroup.zmodModule kill
  have hr : Module.finrank (ZMod 2) G = Module.finrank (ZMod 2) (Parity.V (Fin 2)) := by
    apply Nat.pow_right_injective (a := Fintype.card (ZMod 2)) (by rw [ZMod.card])
    exact (Module.card_eq_pow_finrank (K := ZMod 2) (V := G)).symm.trans ((show
      Fintype.card G = Fintype.card (Parity.V (Fin 2)) from by
        rw [Nat.card_eq_fintype_card] at hc
        simp [hc,Parity.V,ZMod.card]).trans (Module.card_eq_pow_finrank (K := ZMod 2)))
  exact ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ hr).toAddEquiv⟩

theorem both_four_prime (hp : 2 < p) (hc : Fintype.card G = 4*p) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  classical
  have h2 : Nat.Coprime 2 p :=
    ((Fact.out : p.Prime).odd_of_ne_two hp.ne').coprime_two_left
  obtain ⟨H,hq,⟨e⟩⟩ := split_single_prime hc (show Nat.Coprime (2^2) p from h2.pow_left 2)
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  rcases four_cases hq with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩
  · exact Bounds.both_transport (e.trans (a.prodCongr (AddEquiv.refl _))) (both_four_product hp)
  · have ht : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_ofNat (R := ZMod p) (n := 2)]
      exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    exact Bounds.both_transport (e.trans (a.prodCongr (AddEquiv.refl _))) (Parity.both_rank_two ht)

#print axioms split_single_prime
#print axioms four_cases
#print axioms both_four_prime

end Arxiv.«2612.03591».Projection
