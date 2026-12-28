/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Interval

/-!
# The restoration step

A covered interval occupies a whole coset for each of its heights. If
the interval is too short to join up with its translate after an insertion,
both intervals use distinct residues, even in a nonsplit group.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [Finite G] [DecidableEq ι]
  {A : Finset ι} {f : ι → G × ℤ} {q : ℕ} {a b : ℤ} {p : G →+ ZMod q}

theorem height_injective {D : Finset ℤ} (box : ∀ j ∈ D, a ≤ j ∧ j < a+q) :
    Set.InjOn (fun j : ℤ => (j : ZMod q)) D := by
  intro x hx y hy eq
  have h₁ := box x hx
  have h₂ := box y hy
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y q).mp eq
  have he : y-x = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg _)]
    rw [abs_lt]
    constructor <;> omega)
  exact (sub_eq_zero.mp he).symm

omit [DecidableEq ι] [DecidableEq G] in
theorem count_heights (onto : Function.Surjective p)
    {D : Finset ℤ} (distinct : Set.InjOn (fun j : ℤ => (j : ZMod q)) D)
    {X : Finset G} (incl : ∀ j ∈ D, ∀ x, p x = (j : ZMod q) → x ∈ X) :
    D.card * Nat.card p.ker ≤ X.card := by
  classical
  let _ := Fintype.ofFinite p.ker
  choose s hs using onto
  let F : ℤ × p.ker → G := fun t => s (t.1 : ZMod q) + t.2.val
  have hp (t : ℤ × p.ker) : p (F t) = (t.1 : ZMod q) := by
    unfold F
    rw [map_add,hs,show p t.2.val = 0 from t.2.property,add_zero]
  rw [Nat.card_eq_fintype_card, ← card_univ, ← card_product]
  apply card_le_card_of_injOn F
  · intro t ht
    exact incl _ (mem_product.mp ht).1 _ (hp t)
  · rintro ⟨x,u⟩ hx ⟨y,v⟩ hy e
    have h : x = y := distinct (mem_product.mp hx).1 (mem_product.mp hy).1
      (((hp _).symm.trans (congrArg p e)).trans (hp _))
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel e))

omit [DecidableEq ι] in
theorem Covers.cost (h : Covers p A f a b) (onto : Function.Surjective p)
    (size : b-a+1 ≤ q) :
    (b-a+1).toNat * Nat.card p.ker ≤ (sums A (fun i => (f i).1)).card := by
  rw [show b-a+1 = b+1-a by omega,← Int.card_Icc]
  apply count_heights onto (height_injective (a := a) ?_)
  · intro j hj x e
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    apply (sums_iff_card_pos _ _ _).mpr
    exact (show 0 < 2 by decide).trans_le ((h _ hl hu _ e).trans (ordinary_count A f))
  · intro j hj
    have := mem_Icc.mp hj
    omega

omit [DecidableEq ι] in
theorem disjoint_cost {v : ℤ} (h : Covers p A f a b)
    (h' : Covers p A f (a+v) (b+v)) (onto : Function.Surjective p)
    (gap : b-a+1 < v) (half : 2*v ≤ q) :
    (2*(b-a+1).toNat) * Nat.card p.ker ≤ (sums A (fun i => (f i).1)).card := by
  have dx : Disjoint (Icc a b) (Icc (a+v) (b+v)) := by
    apply disjoint_left.mpr
    intro j hj hk
    have := mem_Icc.mp hj
    have := mem_Icc.mp hk
    omega
  have hc : ((Icc a b) ∪ Icc (a+v) (b+v)).card = 2*(b-a+1).toNat := by
    rw [card_union_of_disjoint dx,Int.card_Icc,Int.card_Icc]
    omega
  rw [← hc]
  apply count_heights onto (height_injective (a := a) ?_)
  · intro j hj x e
    apply (sums_iff_card_pos _ _ _).mpr
    refine (show 0 < 2 by decide).trans_le (le_trans ?_ (ordinary_count (j := j) A f))
    rcases mem_union.mp hj with h₁ | h₂
    · exact h _ (mem_Icc.mp h₁).1 (mem_Icc.mp h₁).2 _ e
    · exact h' _ (mem_Icc.mp h₂).1 (mem_Icc.mp h₂).2 _ e
  · intro j hj
    rcases mem_union.mp hj with h₁ | h₂
    · have := mem_Icc.mp h₁
      omega
    · have := mem_Icc.mp h₂
      omega

theorem restore {i : ι} (h : Covers p A f a b) (onto : Function.Surjective p)
    (hi : i ∉ A) (hp : p (f i).1 = ((f i).2 : ZMod q)) (half : 2*(f i).2 ≤ q)
    (budget : (sums (insert i A) (fun j => (f j).1)).card <
      2*(b-a+1).toNat * Nat.card p.ker) :
    Covers p (insert i A) f a (b+(f i).2) := by
  apply extend h hi hp
  by_contra! gap
  obtain ⟨h₁,h₂⟩ := append h hi hp
  exact budget.not_ge (disjoint_cost h₁ h₂ onto gap half)

#print axioms height_injective
#print axioms count_heights
#print axioms Covers.cost
#print axioms disjoint_cost
#print axioms restore

end Arxiv.«2612.03591».Coverage
