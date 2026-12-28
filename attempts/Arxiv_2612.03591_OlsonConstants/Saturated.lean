/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import EndFacts
public import Orient

/-!
# Turning covering information into support bounds and a forced cyclic group
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : Finset G} {q : ℕ} [NeZero q] {p : G →+ ZMod q} {f : G → G × ℤ}

def Saturated (p : G →+ ZMod q) (A : Finset G) (f : G → G × ℤ) : Prop :=
  let h := Nat.card p.ker
  let W := weight A f
  h/2 = zeros A f ∧
    ((h = 1 ∧ Fills p A f 0 W ∧ Covers p A f 3 (W-3)) ∨
    ((h = 3 ∨ h = 5) ∧ Covers p A f 1 (W-1)) ∨
    ((h = 2 ∨ h = 4 ∨ h = 6 ∨ h = 7 ∨ h = 9) ∧
      Fills p A f 0 W ∧ Covers p A f 1 (W-1)))

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem exterior_count (nn : ∀ i ∈ A, 0 ≤ (f i).2) :
    zeros A f + (exterior A f).card = A.card := by
  have e : exterior A f = A.filter fun i => (f i).2 ≠ 0 :=
    filter_congr (fun i hi => by have := nn i hi; omega)
  rw [e,zeros]
  exact card_filter_add_card_filter_not _

theorem end_facts (onto : Function.Surjective p)
    (ha : IsZeroSumFree A) (align : Oriented A p f) (sat : Saturated p A f) :
    Cheap A.card (Nat.card p.ker) (zeros A f) (weight A f) ∧
    EndFacts (Nat.card p.ker) q (sums A id).card (weight A f) := by
  obtain ⟨hp,nn,_,R,hr,eq⟩ := align
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  obtain ⟨x,unique⟩ := unique_signs ha hr
  rw [← eq] at unique
  refine ⟨quadratic hp (fun i hi => (nn i hi).1) inj rfl rfl rfl,?_⟩
  rw [← signed_card hr id,← eq]
  rcases sat.2 with ⟨h,full,mid⟩|⟨h,mid⟩|⟨h,full,mid⟩
  · obtain ⟨hi,lo⟩ := ends_wide unique onto full mid
    rw [h,mul_one] at lo
    exact .inl ⟨h,hi,by omega⟩
  · obtain ⟨hi,lo⟩ := ends_middle unique onto mid
    refine .inr (.inl ⟨h,hi,?_⟩)
    rcases h with h|h <;> rw [h] at lo ⊢ <;> omega
  · obtain ⟨hi,lo⟩ := ends_full unique onto full mid
    refine .inr (.inr ⟨h,hi,?_⟩)
    rcases h with h|h|h|h|h <;> rw [h] at lo ⊢ <;> omega

theorem exceptional_end (onto : Function.Surjective p)
    (ha : IsZeroSumFree A) (align : Oriented A p f) (sat : Saturated p A f)
    (hm : 20 ≤ A.card) (five : Nat.card p.ker = 5)
    (hu : weight A f ≤ q) (small : 2*Fintype.card G+4 ≤ A.card*(A.card+1)) :
    IsAddCyclic G ∧ ∃ s : ℕ, 1 ≤ s ∧ A.card = 5*s+2 ∧ 2*Fintype.card G = 25*s*(s+1) := by
  have hN := Lift.quotient_size p onto
  rw [five] at hN
  rw [hN] at small ⊢
  have hz : zeros A f = 2 := by rw [← sat.1,five]
  obtain ⟨hp,nn,_,R,hr,eq⟩ := align
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  obtain ⟨x,unique⟩ := unique_signs ha hr
  rw [← eq] at unique
  let s := (A.card-2)/5
  let r := (A.card-2)%5
  have number : A.card = 2+5*s+r := by unfold s r; omega
  have nn' : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (nn i hi).1
  have pk := packed hp nn' inj (show A.card = zeros A f + 5*s+r by omega) five.symm
  have eqW := weight_sum nn'
  obtain ⟨hs,zero,total,exactly⟩ := five_arithmetic (by unfold r; omega) number hm pk
    (q := q) (by omega) small
  refine ⟨?_,s,hs,by omega,by nlinarith⟩
  have num := exterior_count nn'
  have mid : Covers p A f 1 ((q : ℤ)-1) := by
    rw [← show weight A f = (q : ℤ) by omega]
    rcases sat.2 with ⟨h,_,_⟩|⟨_,h⟩|⟨h,_,_⟩
    · omega
    · exact h
    · omega
  exact cyclic_exception onto (by rw [five]; decide) (by rw [five]; decide)
    nn' hp inj (s := s) (by rw [five]; omega) (by rw [five]; exact exactly)
    (by omega) mid unique

#print axioms exterior_count
#print axioms end_facts
#print axioms exceptional_end

end Arxiv.«2612.03591».Threshold
