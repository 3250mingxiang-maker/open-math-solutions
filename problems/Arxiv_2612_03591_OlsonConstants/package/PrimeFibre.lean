/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import CosetCoordinates

/-!
# Describing a quotient by a subgroup of prime order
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

structure ProjectionData (π : G →+ Q) (j : ZMod p →+ G) : Prop where
  onto : Function.Surjective π
  inj : Function.Injective j
  lift : ∀ a : G, π a = 0 → ∃ t, j t = a
  zero : ∀ t, π (j t) = 0

omit [DecidableEq G] [DecidableEq Q] in
theorem shifted (data : ProjectionData π j) (eq : π x = π y) :
    ∃ t, x + j t = y := by
  obtain ⟨t,h⟩ := data.lift (y-x) (by rw [map_sub,eq,sub_self])
  exact ⟨t,by rw [h]; abel⟩

omit [DecidableEq G] in
theorem prime_quotient [Fintype G] (l : ℕ) [Fact l.Prime] (hc : Fintype.card G = l*p) :
    ∃ (π : G →+ ZMod l) (j : ZMod p →+ G), ProjectionData π j := by
  classical
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p (G := G)
    (by rw [hc]; exact dvd_mul_left _ _)
  let H := AddSubgroup.zmultiples x
  have hh : Nat.card H = p := (Nat.card_zmultiples x).trans hx
  have hq : Nat.card (G ⧸ H) = l := by
    have he := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [hh,Nat.card_eq_fintype_card,hc] at he
    exact Nat.eq_of_mul_eq_mul_right hp he.symm
  let e := Classical.choice (Projection.prime_equiv H hh)
  let e' := (Classical.choice (Projection.prime_equiv (G ⧸ H) hq)).symm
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

#print axioms shifted
#print axioms prime_quotient

end Arxiv.«2612.03591».Fibres
