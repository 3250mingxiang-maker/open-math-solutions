/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RoundedPattern
public import Available

/-!
# An interval with a rounded start and a reserve of low terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def tryRounded (accept : ℕ → Bool) (h L n low : ℕ) (steps : List ℕ) : Bool :=
  let w := min L (1+steps.sum)
  let r := (L-w+low-1)/low
  let B := leftCost h L+pairCost L steps
  decide (1 ≤ low ∧ low ≤ w ∧ (L-w+(low-1))*h+r ≤ n ∧
    L ≤ 1+steps.sum+r*low ∧ 4*h*(rightCost h L+pairCost L steps) ≤ n*n+h*n) &&
    strongPattern h L steps (n-r) && accept B


variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}


variable {accept : ℕ → Bool}

theorem rounded_series {low : ℕ} {steps : List ℕ}
    (box : Strip p A E f h L) (le : n ≤ E.card)
    (pass : tryRounded accept h L n low steps = true) :
    ∃ B : ℕ, accept B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [tryRounded,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨_,_,avail,fit,cost⟩,test⟩,value⟩ := pass
  obtain ⟨R,sub,size,rangeR⟩ := strip_band box (avail.trans le)
  have hd : n-R.card ≤ (E \ R).card := by rw [card_sdiff_of_subset sub]; omega
  rw [size] at hd
  obtain ⟨S,ss,a,b,seed,width,lo,up⟩ := strong_pattern box sdiff_subset hd test
  have room := allow_weight box le cost
  have wt := (weight_of_range R f low _ rangeR).1
  rw [size,← Nat.cast_mul] at wt
  exact ⟨_,value,seed_reserved box.diagram (ss.trans (sdiff_subset.trans box.part)) box.nn seed
    (sub.trans box.part) (Disjoint.mono_left ss sdiff_disjoint)
    (fun j hj => by have := (rangeR j hj).2; omega) (by omega) box.hi (by omega) lo⟩

#print axioms rounded_series

end Arxiv.«2612.03591».Threshold
