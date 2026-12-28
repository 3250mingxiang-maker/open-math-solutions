/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PrimeFibre

/-!
# A cyclic quotient of order twice an odd prime
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q] {π : G →+ Q}
  {U : Finset Q} {q : Q}

omit [DecidableEq G] in
theorem cycle_product [Finite G] (l : ℕ) [Fact l.Prime] (hl : 2 < l)
    (hc : Nat.card G = 2*l) : Nonempty (G ≃+ ZMod (2*l)) := by
  classical
  let := Fintype.ofFinite G
  have hc' : Fintype.card G = 2*l := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 2 (G := G)
    (by rw [hc']; exact dvd_mul_right _ _)
  obtain ⟨y,hy⟩ := exists_prime_addOrderOf_dvd_card l (G := G)
    (by rw [hc']; exact dvd_mul_left _ _)
  have co : (addOrderOf x).Coprime (addOrderOf y) := by
    rw [hx,hy]
    exact (Nat.coprime_primes Nat.prime_two (Fact.out : l.Prime)).mpr hl.ne
  have cy : IsAddCyclic G := by
    apply isAddCyclic_of_addOrderOf_eq_card (x+y)
    rw [(AddCommute.all x y).addOrderOf_add_eq_mul_addOrderOf_of_coprime co,hx,hy,hc]
  have e : Nonempty (G ≃+ ZMod (Nat.card G)) := ⟨(zmodAddCyclicAddEquiv cy).symm⟩
  rwa [hc] at e

omit [DecidableEq G] in
theorem double_quotient [Fintype G] (l : ℕ) [Fact l.Prime] (hl : 2 < l) (hc : Fintype.card G = 2*l*p) :
    ∃ (π : G →+ ZMod (2*l)) (j : ZMod p →+ G), ProjectionData π j := by
  classical
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p (G := G)
    (by rw [hc]; exact dvd_mul_left _ _)
  let H := AddSubgroup.zmultiples x
  have hh : Nat.card H = p := (Nat.card_zmultiples x).trans hx
  have hq : Nat.card (G ⧸ H) = 2*l := by
    have he := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [hh,Nat.card_eq_fintype_card,hc] at he
    exact Nat.eq_of_mul_eq_mul_right hp he.symm
  let e := Classical.choice (Projection.prime_equiv H hh)
  let e' := Classical.choice (cycle_product (G := G ⧸ H) l hl hq)
  let j := H.subtype.comp e.toAddMonoidHom
  let π := e'.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  refine ⟨π,j,⟨e'.surjective.comp (QuotientAddGroup.mk'_surjective H),
    fun _ _ he => e.injective (Subtype.ext he),?_,?_⟩⟩
  · intro a h
    have ha : a ∈ H := (QuotientAddGroup.eq_zero_iff a).mp
      (e'.injective (h.trans (map_zero e').symm))
    obtain ⟨z,hz⟩ := e.surjective ⟨a,ha⟩
    exact ⟨z,congrArg Subtype.val hz⟩
  · intro t
    exact (congrArg e' ((QuotientAddGroup.eq_zero_iff (j t)).mpr
      (show j t ∈ H from (e t).property))).trans (map_zero e')

#print axioms cycle_product
#print axioms double_quotient

end Arxiv.«2612.03591».Fibres
