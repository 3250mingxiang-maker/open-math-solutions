/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import TripleSpace
public import Starters
public import Middle

/-!
# Building and extending the covered fibre of height three
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : Finset G} {f : G → G × ℤ} {h u R P J : ℕ} {q : ℕ} {p : G →+ ZMod q}

theorem triple_start (hm : 300 ≤ A.card) (high : 24 ≤ h) (wide : 2 ≤ u)
    (slim : 5*h < A.card)
    (deep : A.card ≤ 2*(u*h)+3*h) (maxi : h*(R+J) ≤ 7*A.card)
    (chart : Chart A f h R P J) (sparse : Dense A f h 1 7) (dense : Dense A f h u 10)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f) (cap : 2*zeros A f ≤ h) :
    Covers p A f 3 (weight A f-3) := by
  obtain ⟨hp,nn,_,I,hr,eq⟩ := align
  have nn' : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (nn i hi).1
  have inj : Set.InjOn f A := by
    intro i hi j hj e
    apply injective_signs ha I hi hj
    rw [← eq]
    exact congrArg Prod.fst e
  have count := band_count chart sparse (show 0+1 ≤ 1 by decide)
  obtain ⟨S,ss,size⟩ := exists_subset_card_eq
    (show h/2+4 ≤ (band A f 0 1).card by omega)
  have sa : S ⊆ A := ss.trans (filter_subset _ _)
  have row (i : G) (hi : i ∈ S) : (f i).2 = 1 := by
    have h := (band_bounds (ss hi)).2
    omega
  have seed : Covers p S f 3 3 := by
    simpa using triple_cover onto (fun i hi => hp i (sa hi))
      (fun _ hi _ hj => inj (sa hi) (sa hj)) row (by omega)
  let H := fun B => Covers p B f 3 (3+(weight B f-weight S f))
  have init : H S := by simpa [H] using seed
  have result : H A := by
    apply restore_ordered (f := f) H sa init
    intro B sb ba old i next
    have room := trip_room hm high wide deep maxi chart sparse dense nn' sb ba row size next
    have new := Coverage.extend old next.2.1 (hp i next.1) (by omega)
    unfold H
    rw [weight_insert next.2.1,add_sub_right_comm,← add_assoc]
    exact new
  have cost := (weight_of_range S f 1 1 (fun i hi => ⟨(row i hi).ge,(row i hi).le⟩)).2
  have mid : (A.card : ℤ)-zeros A f ≤ weight A f := by
    have low : (exterior A f).card ≤ ∑ i ∈ exterior A f, ht f i := by
      simpa using sum_le_sum (s := exterior A f)
        (fun i hi => (show 1 ≤ ht f i from positive_ht _ hi))
    have top := exterior_count nn'
    rw [weight_exterior nn']
    omega
  exact finish_seed result hp (by change weight A f ≤ _; omega)

#print axioms triple_start

end Arxiv.«2612.03591».Threshold
