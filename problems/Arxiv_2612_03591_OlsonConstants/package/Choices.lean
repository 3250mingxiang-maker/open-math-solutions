/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Distances
public import Middle
public import Starters

/-!
# Pair choices that enlarge a covered interval
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} {p : G →+ ZMod q}
  {A E D S : Finset G} {f : G → G × ℤ} {h L : ℕ} {i j : G}
  {l u w a b e : ℤ}

/-- Bounds on the width, lower endpoint, and uncovered weight at the upper end. -/
def Prepared (p : G →+ ZMod q) (D : Finset G) (f : G → G × ℤ) (w a b : ℤ) : Prop :=
  ∃ S ⊆ D, ∃ l u, Covers p S f l u ∧ w ≤ u-l+1 ∧ l ≤ a ∧ weight S f-u ≤ b

theorem two_choices (seed : Covers p S f l u) (hi : i ∉ S) (hj : j ∉ insert i S)
    (pi : p (f i).1 = ((f i).2 : ZMod q)) (pj : p (f j).1 = ((f j).2 : ZMod q))
    (le : (f j).2 ≤ (f i).2+(u-l+1)) :
    Covers p (insert j (insert i S)) f (l+(f i).2) (u+(f j).2) := by
  obtain ⟨old,new⟩ := Coverage.append seed hi pi
  have lo := (Coverage.append new hj pj).1
  have up := (Coverage.append old hj pj).2
  intro k hl hu
  by_cases lt : k ≤ u+(f i).2
  · exact lo k hl lt
  · exact up k (by omega) hu

theorem adjoin_choice (box : Strip p A E f h L) (sub : D ⊆ E)
    (hi : i ∈ D) (hj : j ∈ D) (eq : (f j).2 = (f i).2+e) (pos : 1 ≤ e)
    (fit : e ≤ w) (seed : Prepared p ((D.erase i).erase j) f w a b) :
    Prepared p D f (w+e) (a+L-e) (b+L-e) := by
  obtain ⟨S,ss,l,u,seed,width,low,top⟩ := seed
  have sa := sub.trans box.part
  have ii : i ∉ S := fun h => (mem_erase.mp (mem_of_mem_erase (ss h))).1 rfl
  have jj : j ∉ insert i S := by
    intro h
    rcases mem_insert.mp h with e|h
    · rw [e] at eq
      omega
    exact (mem_erase.mp (ss h)).1 rfl
  have ht := box.hi j (sa hj)
  have cov := two_choices seed ii jj (box.diagram i (sa hi)) (box.diagram j (sa hj)) (by omega)
  have sd : S ⊆ D := ss.trans ((erase_subset _ _).trans (erase_subset _ _))
  refine ⟨_,insert_subset hj (insert_subset hi sd),_,_,cov,by omega,by omega,?_⟩
  rw [weight_insert jj,weight_insert ii]
  omega

theorem row_start [Fintype G] (box : Rectangle p A E f h L) (large : 3 ≤ L) (few : L ≤ 10)
    (sub : D ⊆ E) (size : E.card ≤ D.card+(L-4)+4) :
    Prepared p D f 1 (3*L) ((((h/2 : ℕ) : ℤ)+1)*L) := by
  have hd := still_dense box D large few size
  have hh := medium_rows box large few
  have ha : L*(h/2+3) < D.card := by
    have m := Nat.mul_le_mul_left L (show 3*(h/2+3) ≤ 2*h by omega)
    nlinarith
  obtain ⟨w,hw,wl,crowd⟩ := crowded box.toStrip sub ha
  obtain ⟨S,ss,hs⟩ := exists_subset_card_eq (show h/2+4 ≤ (D.filter fun i => (f i).2 = w).card by omega)
  have sd := ss.trans (filter_subset _ D)
  have sa := sd.trans (sub.trans box.part)
  have row : ∀ i ∈ S, (f i).2 = w := fun i hi => (mem_filter.mp (ss hi)).2
  have cov := triple_cover box.onto (fun i hi => box.diagram i (sa hi)) (rect_inj box.toStrip sa)
    row (by rw [← box.size]; omega)
  refine ⟨S,sd,_,_,cov,by omega,by omega,?_⟩
  have ub := (weight_of_range S f w w (fun i hi =>
    ⟨(row i hi).ge,(row i hi).le⟩)).2
  rw [hs] at ub
  rw [Nat.cast_add,Nat.cast_ofNat] at ub
  nlinarith [mul_le_mul_of_nonneg_left wl (Int.natCast_nonneg (h/2))]

#print axioms two_choices
#print axioms adjoin_choice
#print axioms row_start

end Arxiv.«2612.03591».Threshold
