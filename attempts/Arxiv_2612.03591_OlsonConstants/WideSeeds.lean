/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Crossed
public import PackTests

/-!
# Combining two heights with width choices and a reserve
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E : Finset G} {f : G → G × ℤ} {h L n i r l w g : ℕ}

omit [Fintype G] [DecidableEq G] in
theorem crossed_weight (box : Strip p A E f h L) (low : n ≤ E.card)
    (cost : 4*h*((h+i)*L-g) ≤ n*n+h*n) :
    2*((h : ℤ)*L+i*(L : ℤ)-g) ≤ weight A f := by
  have budget := cost.trans (Nat.add_le_add (Nat.mul_le_mul low low) (Nat.mul_le_mul_left h low))
  have eq : (4 : ℤ)*h*(((h+i)*L-g : ℕ) : ℤ) ≤
      (E.card : ℤ)*E.card+h*(E.card : ℤ) := by exact_mod_cast budget
  have h₁ : ((h+i : ℕ) : ℤ)*L-g ≤ (((h+i)*L-g : ℕ) : ℤ) := by
    rw [← Nat.cast_mul]
    omega
  rw [Nat.cast_add] at h₁
  have pos : 0 < (h : ℤ) := by exact_mod_cast box.pos
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [box.packed,eq,mul_le_mul_of_nonneg_left h₁ pos.le]

theorem wide_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (test : crossedTest h L n i g r l w = true) (gain : gains L i = g) :
    Covers p A f (2*L+i*(L : ℤ)-g) (weight A f-(2*L+i*(L : ℤ)-g)) := by
  simp only [crossedTest,decide_eq_true_eq] at test
  obtain ⟨_,_,_,large,few,avail,fit,reach,density,many,cost⟩ := test
  obtain ⟨R,sub,size,rangeR⟩ := strip_band box (avail.trans low)
  have hd : n-r-2*i+2*i ≤ (E \ R).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨S,ss,a,b,seed,width,lo,up⟩ :=
    select_wide box (by omega) many i density sdiff_subset hd
  rw [gain] at width lo up
  have room := crossed_weight box low cost
  have wt := (weight_of_range R f l w rangeR).1
  rw [size,← Nat.cast_mul] at wt
  exact seed_reserved box.diagram (ss.trans (sdiff_subset.trans box.part)) box.nn seed
    (sub.trans box.part) (Disjoint.mono_left ss sdiff_disjoint)
    (fun j hj => by have := (rangeR j hj).2; omega) (by omega) box.hi (by omega) lo

#print axioms crossed_weight
#print axioms wide_seed

end Arxiv.«2612.03591».Threshold
