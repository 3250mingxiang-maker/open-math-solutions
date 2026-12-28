/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FourChoices

/-!
# Combining a dense row with pairs of prescribed height differences
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E D : Finset G} {f : G → G × ℤ} {h L d : ℕ}

theorem selected_row (box : Strip p A E f h L) (sub : D ⊆ E)
    (row : L*((h+1)/2+2) < D.card) :
    Prepared p D f 1 (3*L) ((((h+1)/2 : ℕ) : ℤ)*L) := by
  obtain ⟨w,hw,wl,crowd⟩ := crowded box sub row
  obtain ⟨S,ss,hs⟩ := exists_subset_card_eq
    (show (h+1)/2+3 ≤ (D.filter fun i => (f i).2 = w).card by omega)
  have sd := ss.trans (filter_subset _ D)
  have sa := sd.trans (sub.trans box.part)
  have row : ∀ i ∈ S, (f i).2 = w := fun i hi => (mem_filter.mp (ss hi)).2
  have cov := triple_cover box.onto (fun i hi => box.diagram i (sa hi)) (rect_inj box sa)
    row (by rw [← box.size]; omega)
  refine ⟨S,sd,_,_,cov,by omega,by omega,?_⟩
  have ub := (weight_of_range S f w w (fun i hi =>
    ⟨(row i hi).ge,(row i hi).le⟩)).2
  rw [hs,Nat.cast_add,Nat.cast_ofNat] at ub
  nlinarith [mul_le_mul_of_nonneg_left wl (Int.natCast_nonneg ((h+1)/2))]

theorem select_pairs (box : Strip p A E f h L) (large : 3 ≤ L)
    (row : L*((h+1)/2+2) < d)
    (r : ℕ) (dense : 2*(L*h) < 3*(d+2) ∨ 4 ≤ h ∧ (L+r)*h < 2*(d+2*r))
    (sub : D ⊆ E) (limit : d+2*r ≤ D.card) :
    Prepared p D f (1+gains L r) (3*L+r*(L : ℤ)-gains L r)
      (((((h+1)/2 : ℕ) : ℤ)*L)+r*(L : ℤ)-gains L r) := by
  induction r generalizing D with
  | zero =>
    simpa only [gains,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_zero,add_zero] using
      selected_row box sub (by omega)
  | succ r ih =>
    let e : ℤ := min ((r : ℤ)+1) ((L : ℤ)/2)
    have pos : 1 ≤ e := by unfold e; omega
    have fit : e ≤ 1+gains L r := by have := gains_low large r; unfold e; omega
    obtain ⟨⟨i,hi,j,hj,eq⟩,rest⟩ := dense_step box sub limit dense pos
      (by unfold e; omega) (by unfold e; omega)
    have bound : d+2*r ≤ ((D.erase i).erase j).card := by
      have := pred_card_le_card_erase (s := D.erase i) (a := j)
      have := card_erase_of_mem hi
      omega
    have recov := ih rest ((erase_subset _ _).trans ((erase_subset _ _).trans sub)) bound
    have seed := adjoin_choice box sub hi hj eq pos fit recov
    rw [gains_inc]
    unfold e at seed
    convert seed using 1 <;> push_cast <;> ring

#print axioms selected_row
#print axioms select_pairs

end Arxiv.«2612.03591».Threshold
