/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Adjacent
public import Middle

/-!
# Shifting by all subsets up to a specified size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

omit [Fintype G] in
theorem in_more (seed : Covers p S f a b) (sub : S ⊆ A) : Covers p A f a b := by
  intro y lo hi x hx
  refine (seed y lo hi x hx).trans (card_le_card ?_)
  intro T ht
  exact mem_reps.mpr ⟨(mem_reps.mp ht).1.trans sub,(mem_reps.mp ht).2⟩

omit [Fintype G] in
theorem with_reserve (hp : Compatible p A f) (part : E ⊆ A)
    (sub : R ⊆ E) (seed : Covers p (E \ R) f a b) :
    Covers p A f (a+weight R f) (b+weight R f) := by
  have hr : Compatible p (E \ R) f :=
    fun i hi => hp i (part (mem_sdiff.mp hi).1)
  have mid := Coverage.reflect seed hr
  have both := Coverage.reflect (in_more mid sdiff_subset)
    (show Compatible p E f from fun i hi => hp i (part hi))
  have eq : weight E f = weight (E \ R) f+weight R f := by
    rw [← weight_union f sdiff_disjoint,sdiff_union_of_subset sub]
  change Covers p E f (weight E f-(weight (E \ R) f-a)) (weight E f-(weight (E \ R) f-b)) at both
  apply in_more _ part
  exact both.restrict (by omega) (by omega)

def highWeight (h n r : ℕ) : ℕ := r*((n-r)/h+1)

theorem with_shifts (box : Strip p A E f h L) (low : n ≤ E.card) (within : r ≤ n)
    (gap : r = 0 ∨ ((L-(n-1)/h : ℕ) : ℤ) ≤ b-a+1)
    (all : ∀ R ⊆ E, R.card ≤ r → Covers p (E \ R) f a b) :
    Covers p A f a (b+highWeight h n r) := by
  by_cases none : r = 0
  · have small := all ∅ (empty_subset _) (by simp)
    rw [sdiff_empty] at small
    simpa [highWeight,none] using in_more small box.part
  have many : (L-(L-(n-1)/h))*h < E.card := by
    have base (x y : ℕ) : x-(x-y) ≤ y := by omega
    have bound := Nat.mul_le_mul_right h (base L ((n-1)/h))
    have := bound.trans (Nat.div_mul_le_self _ h)
    omega
  obtain ⟨S,se,size,rangeS⟩ := strip_band (l := (n-r)/h+1) (w := L) (r := r) box (by
    rw [Nat.sub_self,zero_add,Nat.add_sub_cancel]
    have := Nat.div_mul_le_self (n-r) h
    omega)
  have high := (weight_of_range _ _ _ _ rangeS).1
  rw [size,← Nat.cast_mul] at high
  have full := span_shifts box many (gap.resolve_left none)
    (r := r) (fun R sub size => with_reserve box.diagram box.part sub (all R sub size)) se size.le
  exact full.restrict le_rfl (add_le_add_right high _)

#print axioms in_more
#print axioms with_reserve
#print axioms with_shifts

end Arxiv.«2612.03591».Threshold
