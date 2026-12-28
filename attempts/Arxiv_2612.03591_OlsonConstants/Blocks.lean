/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Tall

/-!
# Using the verified surplus to start with two height blocks
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E R : Finset G} {f : G → G × ℤ} {h L n : ℕ}

theorem block_surplus (box : Strip p A E f h L) (low : n ≤ E.card)
    (test : twoBlockTest h L n = true) (sub : R ⊆ E) (light : weight R f < L) :
    L*h+4*h+7 ≤ 2*(E \ R).card := by
  simp only [twoBlockTest,decide_eq_true_eq] at test
  let s := (2*n-(L*h+4*h+7))/2
  have form : R.card*(R.card+h) ≤ 2*h*(L-1) := by
    have hs := reserve_size box sub
    have levels := box.levels
    have diff : ((L-1 : ℕ) : ℤ) = L-1 := by omega
    have less : weight R f ≤ (L : ℤ)-1 := by omega
    have endpt : (R.card : ℤ)*(R.card+h) ≤ 2*(h : ℤ)*((L-1 : ℕ) : ℤ) := by
      rw [diff]
      nlinarith [mul_le_mul_of_nonneg_left less (Int.natCast_nonneg h)]
    exact_mod_cast endpt
  have enough : R.card ≤ s := by
    by_contra! too
    have hi := Nat.mul_le_mul (show s+1 ≤ R.card by omega)
      (show s+1+h ≤ R.card+h by omega)
    exact (test.2.not_ge (hi.trans form))
  rw [card_sdiff_of_subset sub]
  unfold s at enough
  omega

theorem block_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (test : twoBlockTest h L n = true) :
    Covers p A f (2*L) (weight A f-2*L) := by
  obtain ⟨R,sub,i,mem,light,reach,lo,up⟩ :=
    reserve_exists box.levels (enough_weight box)
  have tall := box.tall i mem
  have small := box.hi i (box.part mem)
  have eq : (ht f i : ℤ) = (f i).2 := Int.toNat_of_nonneg (by omega)
  obtain ⟨S,ss,l,u,seed,hi,cost,top⟩ :=
    long_blocks (D := E \ R) (t := ht f i) box (sdiff_subset.trans box.part)
      (by omega) (by omega) (fun j h => by rw [eq]; exact up j h)
      (block_surplus box low test sub light)
  exact seed_reserved box.diagram (ss.trans (sdiff_subset.trans box.part)) box.nn
      seed (sub.trans box.part) (Disjoint.mono_left ss sdiff_disjoint)
      (fun j hj => by have := lo j hj; omega) (by omega) box.hi cost top

#print axioms block_surplus
#print axioms block_seed

end Arxiv.«2612.03591».Threshold
