/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Patterns
public import PaidRoute

/-!
# Paying for a prescribed sequence of height differences
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

def seriesTest (m h L k n mode low : ℕ) (steps : List ℕ) : Bool :=
  let w := min L (1+steps.sum)
  let r := (L-w+low-1)/low
  let B := firstCost L mode+pairCost L steps
  decide (1 ≤ low ∧ low ≤ w ∧ (L-w+(low-1))*h+r ≤ n ∧
    L ≤ 1+steps.sum+r*low ∧ 4*h*(otherCost h L mode+pairCost L steps) ≤ n*n+h*n) &&
    patternTest h L mode steps (n-r) && repaid m h k B

omit [DecidableEq G] [Fintype G] in
theorem allow_weight (box : Strip p A E f h L) (low : n ≤ E.card)
    (charge : 4*h*B ≤ n*n+h*n) : 2*(B : ℤ) ≤ weight A f := by
  have budget := charge.trans (Nat.add_le_add (Nat.mul_le_mul low low) (Nat.mul_le_mul_left h low))
  have eq : (4 : ℤ)*h*B ≤ (E.card : ℤ)*E.card+h*(E.card : ℤ) := by exact_mod_cast budget
  have pos : 0 < (h : ℤ) := by exact_mod_cast box.pos
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [box.packed,eq]

theorem series_seed {mode low : ℕ} {steps : List ℕ}
    (box : Strip p A E f h L) (le : n ≤ E.card)
    (pass : seriesTest m h L k n mode low steps = true) :
    ∃ B : ℕ, repaid m h k B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [seriesTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨_,_,avail,fit,cost⟩,test⟩,value⟩ := pass
  obtain ⟨R,sub,size,rangeR⟩ := strip_band box (avail.trans le)
  have hd : n-R.card ≤ (E \ R).card := by rw [card_sdiff_of_subset sub]; omega
  rw [size] at hd
  obtain ⟨S,ss,a,b,seed,width,lo,up⟩ := pattern_sound box sdiff_subset hd test
  have room := allow_weight box le cost
  have wt := (weight_of_range R f low _ rangeR).1
  rw [size,← Nat.cast_mul] at wt
  exact ⟨_,value,seed_reserved box.diagram (ss.trans (sdiff_subset.trans box.part)) box.nn seed
    (sub.trans box.part) (Disjoint.mono_left ss sdiff_disjoint)
    (fun j hj => by have := (rangeR j hj).2; omega) (by omega) box.hi (by omega) lo⟩

#print axioms allow_weight
#print axioms series_seed

end Arxiv.«2612.03591».Threshold
