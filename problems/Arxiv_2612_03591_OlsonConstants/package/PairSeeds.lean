/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RowPairing
public import SlotReserve

/-!
# Adding the reserved terms after two or three pairs
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E : Finset G} {f : G → G × ℤ} {h L n i r l w g : ℕ}

omit [Fintype G] [DecidableEq G] in
theorem sufficient_weight (box : Strip p A E f h L) (low : n ≤ E.card)
    (cost : 4*h*(((h+1)/2+i)*L-g) ≤ n*n+h*n) :
    2*((((h+1)/2 : ℕ) : ℤ)*L+i*(L : ℤ)-g) ≤ weight A f := by
  have budget := cost.trans (Nat.add_le_add (Nat.mul_le_mul low low) (Nat.mul_le_mul_left h low))
  have eq : (4 : ℤ)*h*((((h+1)/2+i)*L-g : ℕ) : ℤ) ≤
      (E.card : ℤ)*E.card+h*(E.card : ℤ) := by exact_mod_cast budget
  have h₁ : (((h+1)/2+i : ℕ) : ℤ)*L-g ≤ ((((h+1)/2+i)*L-g : ℕ) : ℤ) := by
    rw [← Nat.cast_mul]
    omega
  rw [Nat.cast_add] at h₁
  have pos : 0 < (h : ℤ) := by exact_mod_cast box.pos
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [box.packed,eq,mul_le_mul_of_nonneg_left h₁ pos.le]

theorem row_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (test : rowTest h L n i g r l w = true) (gain : gains L i = g) :
    Covers p A f (3*L+i*(L : ℤ)-g) (weight A f-(3*L+i*(L : ℤ)-g)) := by
  simp only [rowTest,decide_eq_true_eq] at test
  obtain ⟨_,_,_,large,few,avail,fit,reach,density,many,cost⟩ := test
  obtain ⟨R,sub,size,rangeR⟩ := strip_band box (avail.trans low)
  have hd : n-r-2*i+2*i ≤ (E \ R).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨S,ss,a,b,seed,width,lo,up⟩ :=
    select_pairs box (by omega) many i density sdiff_subset hd
  rw [gain] at width lo up
  have room := sufficient_weight box low cost
  have wt := (weight_of_range R f l w rangeR).1
  rw [size,← Nat.cast_mul] at wt
  exact seed_reserved box.diagram (ss.trans (sdiff_subset.trans box.part)) box.nn seed
    (sub.trans box.part) (Disjoint.mono_left ss sdiff_disjoint)
    (fun j hj => by have := (rangeR j hj).2; omega) (by omega) box.hi (by omega) lo

theorem pair_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (test : rowTest h L n 2 3 (L-4) 1 4 = true) :
    Covers p A f (5*L-3) (weight A f-(5*L-3)) := by
  have hL : 4 ≤ L := by simp only [rowTest,decide_eq_true_eq] at test; omega
  have gain := gains_two (show 3 ≤ L by omega)
  rw [ite_eq_right (by omega : L ≠ 3)] at gain
  convert row_seed box low test (by simpa using gain) using 1 <;> norm_num <;> ring

theorem three_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (test : rowTest h L n 3 6 2 3 7 = true) :
    Covers p A f (6*L-6) (weight A f-(6*L-6)) := by
  have hL : 7 ≤ L := by simp only [rowTest,decide_eq_true_eq] at test; omega
  have gain : gains L 3 = 6 := by
    rw [show 3 = 2+1 by rfl,gains_inc,gains_two (by omega),ite_eq_right (by omega : L ≠ 3)]
    omega
  convert row_seed box low test (by simpa using gain) using 1 <;> norm_num <;> ring

#print axioms sufficient_weight
#print axioms row_seed
#print axioms pair_seed
#print axioms three_seed

end Arxiv.«2612.03591».Threshold
