/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PairCheck
public import LabelEquiv
public import Factors
public import Cover
public import SmallParity
public import Transfer
public import Profile

/-!
# From single types to all groups, with two applications of the binary bounds
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Orbit

open Finset Support Growth

open Bounds

/-- The exclusion for one list of elementary divisors. -/
def Eliminated (f : List ℕ) (k : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
    f.prod = Fintype.card G → Labels f G →
      ∀ A : Finset G, A.card = k → ¬ IsZeroSumFree A

variable {f : List ℕ} {n k : ℕ}

theorem by_run {rows : List Row} {plan : Plan} (test : run f k rows plan = true)
    (two : 2 ≤ k) (small : k ≤ 250) : Eliminated f k := by
  classical
  intro G _ _ order h
  exact run_sound h order test two small

theorem identified {G : Type} [AddCommGroup G] [Fintype G]
    (hn : Fintype.card G = n) (lo : 25 < n) (hi : n < 75) (hk : candidate n+1 = k)
    (checked : ∀ f ∈ types n, Eliminated f k) : TargetExcluded G := by
  have no : ¬ Special (Fintype.card G) := by
    rintro ⟨_,s,hs,eq⟩
    rw [hn] at eq
    have : 2 ≤ s := by
      by_contra! bad
      rw [show s=1 by omega] at eq
      omega
    nlinarith
  obtain ⟨f,h,ord,pf,⟨lab⟩⟩ := label_group G
  have mem : f ∈ types n := by
    rw [← hn,← h]
    exact get_decomposition pf ord (by have := divisor_count pf; omega)
      (fun a ha => (pf a ha).two_le)
  intro A size
  unfold target at size
  rw [ite_eq_right (fun a => no a.1),hn,hk] at size
  exact checked f mem G h lab A size

theorem binary_48 : Eliminated [2,2,2,2,3] 10 := by
  classical
  intro G _ _ size h A card hf
  obtain ⟨l⟩ := binary_labels 4 3
  obtain ⟨e⟩ := same_labels h l size.symm (by
    rw [Fintype.card_prod,Fintype.card_fun,ZMod.card,ZMod.card,Fintype.card_fin]
    decide)
  have bound := Cover.binary_three_card (I := Fin 4) (by simp) (free_transport e hf)
  rw [card_image_of_injective _ e.injective,Fintype.card_fin,card] at bound
  omega

theorem binary_eight (p : ℕ) [Fact p.Prime] (hp : 2 < p) (hk : 2*(8*p) ≤ k*k) :
    Eliminated [2,2,2,p] k := by
  classical
  intro G _ _ size h A card hf
  obtain ⟨l⟩ := binary_labels 3 p
  obtain ⟨e⟩ := same_labels h l size.symm (by
    rw [Fintype.card_prod,Fintype.card_fun,ZMod.card,ZMod.card,Fintype.card_fin]
    simp
    ring)
  refine (Parity.both_rank_three_prime hp).1 _ ?_ (free_transport e hf)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [sq,card_image_of_injective _ e.injective,card]
  have c : Fintype.card (Parity.V (Fin 3) × ZMod p) = 8*p := by
    simp [Parity.V,ZMod.card]
  rw [c]
  exact_mod_cast hk

theorem binary_56 : Eliminated [2,2,2,7] 11 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact binary_eight 7 (by decide) (by decide)

#print axioms by_run
#print axioms identified
#print axioms binary_48
#print axioms binary_eight
#print axioms binary_56

end Arxiv.«2612.03591».Exhaust.Orbit
