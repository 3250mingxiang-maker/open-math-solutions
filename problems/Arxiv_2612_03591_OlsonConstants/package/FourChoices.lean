/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Choices

/-!
# Choosing one term from each pair to extend the starting interval
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

def gains (L : ℕ) (r : ℕ) : ℤ :=
  ∑ i ∈ range r, min ((i : ℤ)+1) ((L : ℤ)/2)

theorem gains_inc (L r : ℕ) : gains L (r+1) = gains L r + min ((r : ℤ)+1) ((L : ℤ)/2) :=
  sum_range_succ _ _

theorem gains_low {L : ℕ} (large : 3 ≤ L) (r : ℕ) : (r : ℤ) ≤ gains L r := by
  induction r with
  | zero => simp [gains]
  | succ r ih => rw [gains_inc]; omega

theorem gains_two {L : ℕ} (large : 3 ≤ L) :
    gains L 2 = if L = 3 then 2 else 3 := by
  rw [show 2 = 1+1 by rfl,gains_inc,show (1 : ℕ) = 0+1 by rfl,gains_inc]
  simp only [gains,range_zero,sum_empty,Nat.cast_zero,Nat.cast_one,Nat.cast_add]
  split <;> omega

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E D : Finset G} {f : G → G × ℤ} {h L : ℕ}

theorem add_choices (box : Rectangle p A E f h L) (large : 3 ≤ L) (few : L ≤ 10)
    (r : ℕ) (sub : D ⊆ E) (limit : E.card+2*r ≤ D.card+(L-4)+4) :
    Prepared p D f (1+gains L r) (3*L+r*(L : ℤ)-gains L r)
      (((((h/2 : ℕ) : ℤ)+1)*L)+r*(L : ℤ)-gains L r) := by
  induction r generalizing D with
  | zero =>
    simpa only [gains,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_zero,add_zero] using
      row_start box large few sub (by omega)
  | succ r ih =>
    let e : ℤ := min ((r : ℤ)+1) ((L : ℤ)/2)
    have pos : 1 ≤ e := by unfold e; omega
    have fit : e ≤ 1+gains L r := by have := gains_low large r; unfold e; omega
    obtain ⟨i,hi,j,hj,eq⟩ := height_difference box.toStrip sub
      (still_dense box D large few (by omega)) pos
      (by unfold e; omega)
    have bound : E.card+2*r ≤ ((D.erase i).erase j).card+(L-4)+4 := by
      have := pred_card_le_card_erase (s := D.erase i) (a := j)
      have := card_erase_of_mem hi
      omega
    have recov := ih ((erase_subset _ _).trans ((erase_subset _ _).trans sub)) bound
    have seed := adjoin_choice box.toStrip sub hi hj eq pos fit recov
    rw [gains_inc]
    unfold e at seed
    convert seed using 1 <;> push_cast <;> ring

#print axioms gains_inc
#print axioms gains_low
#print axioms gains_two
#print axioms add_choices

end Arxiv.«2612.03591».Threshold
