/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import WideSeeds

/-!
# A common conclusion for all the choices of heights
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E : Finset G} {f : G → G × ℤ}
  {m h L k n i l : ℕ} {dual : Bool}

theorem band_gain (choices : i = 2 ∨ i = 3 ∨ i = 4) (many : 2*i ≤ L) :
    gains L i = ((if i = 2 then 3 else if i = 3 then 6 else 10 : ℕ) : ℤ) := by
  rcases choices with rfl|rfl|rfl
  · rw [gains_two (by omega),ite_eq_right (by omega : L ≠ 3)]
    norm_num
  · rw [show 3 = 2+1 by rfl,gains_inc,gains_two (by omega),ite_eq_right (by omega : L ≠ 3)]
    norm_num
    omega
  · rw [show 4 = (2+1)+1 by rfl,gains_inc,gains_inc,gains_two (by omega),
      ite_eq_right (by omega : L ≠ 3)]
    norm_num
    omega

theorem band_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (pass : bandTest m h L k n i l dual = true) :
    ∃ B : ℕ, repaid m h k B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [bandTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨choices,pass⟩ := pass
  cases dual
  · simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at pass
    obtain ⟨test,value⟩ := pass
    have many : 2*i ≤ L := by simp only [rowTest,decide_eq_true_eq] at test; omega
    have cov := row_seed box low test (band_gain choices many)
    have cheap : (if i = 2 then 3 else if i = 3 then 6 else 10 : ℕ) ≤ (3+i)*L := by
      rcases choices with rfl|rfl|rfl <;> norm_num <;> omega
    refine ⟨_,value,?_⟩
    rw [Nat.cast_sub cheap,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,add_mul]
    exact cov
  · simp only [↓reduceIte,Bool.and_eq_true] at pass
    obtain ⟨test,value⟩ := pass
    have many : 2*i ≤ L := by simp only [crossedTest,decide_eq_true_eq] at test; omega
    have cov := wide_seed box low test (band_gain choices many)
    have cheap : (if i = 2 then 3 else if i = 3 then 6 else 10 : ℕ) ≤ (2+i)*L := by
      rcases choices with rfl|rfl|rfl <;> norm_num <;> omega
    refine ⟨_,value,?_⟩
    rw [Nat.cast_sub cheap,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,add_mul]
    exact cov

#print axioms band_gain
#print axioms band_seed

end Arxiv.«2612.03591».Threshold
