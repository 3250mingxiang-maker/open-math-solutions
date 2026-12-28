/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Stage

/-!
# Restoring all deleted terms

A path remembers only the support budgets at the successive insertions.
The function u is indexed by the size immediately before each insertion.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {A C : Finset ι} {f : ι → G × ℤ} {q : ℕ} {p : G →+ ZMod q} {u : ℕ → ℕ}

inductive Chain (C : Finset ι) (f : ι → G × ℤ) (u : ℕ → ℕ) : Finset ι → Prop
  | seed : Chain C f u C
  | step {A : Finset ι} {i : ι} (prev : Chain C f u A) (fresh : i ∉ A)
      (cost : (sums (insert i A) (fun j => (f j).1)).card ≤ u A.card) :
      Chain C f u (insert i A)

theorem Chain.subset (steps : Chain C f u A) : C ⊆ A := by
  induction steps with
  | seed => exact Subset.rfl
  | step _ _ _ ih => exact ih.trans (subset_insert _ _)

omit [AddCommGroup G] [DecidableEq ι] [DecidableEq G] in
theorem zero_mono (hs : C ⊆ A) (f : ι → G × ℤ) : zeros C f ≤ zeros A f :=
  card_le_card (filter_subset_filter _ hs)

omit [DecidableEq G] in
theorem weight_insert {i : ι} (hi : i ∉ A) (f : ι → G × ℤ) :
    weight (insert i A) f = weight A f + (f i).2 := by
  simp [weight,sum_insert hi,add_comm]

variable [Finite G] {B Ω : ℤ} {h L : ℕ}

omit [DecidableEq ι] [DecidableEq G] in
theorem budget_lt (hp : Compatible p A f) (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (inj : Set.InjOn (fun i => (f i).1) A)
    {c U : ℕ} (hk : h = Nat.card p.ker)
    (hc : c ≤ A.card) (ha : zeros A f ≤ L) (hl : 2*L ≤ h)
    (allowance : (4*B-2)*h-((h : ℤ)-2*L)*c+L*((h : ℤ)-L) ≤ Ω)
    (room : (U : ℤ) < (A.card : ℤ)^2-Ω) :
    U < 2*(weight A f-B-B+1).toNat*Nat.card p.ker := by
  have lower := width hp nn inj hk hc ha hl allowance
  have hy : weight A f-2*B+1 ≤ (((weight A f-B-B+1).toNat : ℕ) : ℤ) := by omega
  rw [← hk,← Int.ofNat_lt]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg h)]

theorem recover (steps : Chain C f u A) (onto : Function.Surjective p)
    (start : Covers p C f B (weight C f-B))
    (hp : Compatible p A f) (nn : ∀ i ∈ A, 0 ≤ (f i).2 ∧ 2*(f i).2 ≤ q)
    (inj : Set.InjOn (fun i => (f i).1) A)
    (hk : h = Nat.card p.ker) (ha : zeros A f ≤ L) (hl : 2*L ≤ h)
    (allowance : (4*B-2)*h-((h : ℤ)-2*L)*C.card+L*((h : ℤ)-L) ≤ Ω)
    (room : ∀ k : ℕ, C.card ≤ k → k < A.card → (u k : ℤ) < (k : ℤ)^2-Ω) :
    Covers p A f B (weight A f-B) := by
  induction steps with
  | seed => exact start
  | @step A i prev fresh cost ih =>
    have hs := subset_insert i A
    have hlt : A.card < (insert i A).card := by rw [card_insert_of_notMem fresh]; omega
    have hp' : Compatible p A f := fun j hj => hp j (hs hj)
    have nn' : ∀ j ∈ A, 0 ≤ (f j).2 ∧ 2*(f j).2 ≤ q := fun j hj => nn j (hs hj)
    have inj' : Set.InjOn (fun j => (f j).1) A := inj.mono (by exact_mod_cast hs)
    have ha' : zeros A f ≤ L := (zero_mono hs f).trans ha
    have old := ih hp' nn' inj' ha' (fun k hk₁ hk₂ => room k hk₁ (hk₂.trans hlt))
    have hc := card_le_card prev.subset
    have hb := budget_lt hp' (fun j hj => (nn' j hj).1) inj' hk hc ha' hl allowance
      (room _ hc hlt)
    rw [weight_insert fresh,add_sub_right_comm]
    exact restore old onto fresh (hp i (mem_insert_self _ _)) (nn i (mem_insert_self _ _)).2
      (cost.trans_lt hb)

omit [DecidableEq ι] in
theorem central_support [NeZero q] (onto : Function.Surjective p)
    (cover : Covers p A f B (weight A f-B))
    {x : G} (unique : (reps A (fun i => (f i).1) x).card = 1)
    (hk : h = Nat.card p.ker)
    (lower : (A.card : ℤ)^2-Ω ≤ 2*h*(weight A f-2*B+1)) :
    (A.card : ℤ)^2-Ω ≤ 2*((sums A (fun i => (f i).1)).card : ℤ) := by
  have hw := cover.cost onto (cover.unique_gap unique).le
  rw [← hk,← Int.ofNat_le] at hw
  push_cast at hw
  have hy : weight A f-2*B+1 ≤ (((weight A f-B-B+1).toNat : ℕ) : ℤ) := by omega
  linarith [mul_le_mul_of_nonneg_right hy (Int.natCast_nonneg h)]

#print axioms Chain.subset
#print axioms zero_mono
#print axioms weight_insert
#print axioms budget_lt
#print axioms recover
#print axioms central_support

end Arxiv.«2612.03591».Coverage
