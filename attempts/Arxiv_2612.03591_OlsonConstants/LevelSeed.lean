/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import EqualPairs
public import SlotReserve
public import Middle
public import LastWidth

/-!
# Extending the first covered fibre through three levels
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S R : Finset G} {f : G → G × ℤ} {h L j g n : ℕ}

theorem level_complete (box : Strip p A E f h L) (hr : R ⊆ E) (start : g ≤ (sums (A \ E) id).card)
    (avail : 2*j+1+L*(h/2)+R.card ≤ E.card) (enough : 2 ≤ h) (none : holes h (h-g) j = 0) :
    ∃ S ⊆ A \ R, ∃ u : ℤ, Covers p S f u u ∧ weight S f = 2*u ∧ u ≤ (j+1 : ℤ)*L ∧
      A \ S ⊆ E ∧ E.card ≤ (A \ S).card + 2*j+2 := by
  obtain ⟨S,sub,base,u,X,hit,_,num,eq,small,deficit⟩ := level_run box hr start j avail
  have fill := attained_fills hit (by rw [← box.size]; omega)
  obtain ⟨D,sd,big,w,row⟩ := level_remaining box hr base sub num avail
  have de := sd.trans sdiff_subset
  have da := de.trans sdiff_subset
  obtain ⟨y,hy,x,hx,yx⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have xx := (mem_sdiff.mp (sd hx)).2
  have yy : y ∉ insert x S := fun r =>
    (mem_sdiff.mp (sd hy)).2 ((mem_insert.mp r).resolve_left yx)
  have same := (row y hy).trans (row x hx).symm
  have twice := doubled fill xx yy (box.diagram _ (da hx)) (box.diagram _ (da hy)) same
  refine ⟨_,insert_subset (de hy) (insert_subset (de hx) sub),_,twice,?_,?_,?_,?_⟩
  · rw [weight_insert yy,weight_insert xx,same,eq]
    omega
  · have := box.hi x (da hx)
    nlinarith
  · intro i hi
    obtain ⟨hi,notin⟩ := mem_sdiff.mp hi
    by_contra h
    exact notin (mem_insert_of_mem (mem_insert_of_mem (base (mem_sdiff.mpr ⟨hi,h⟩))))
  · have inA : insert y (insert x S) ⊆ A :=
      (insert_subset (de hy) (insert_subset (de hx) sub)).trans sdiff_subset
    rw [card_sdiff_of_subset inA,card_insert_of_notMem yy,card_insert_of_notMem xx]
    have := card_le_card box.part
    omega

theorem low_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (test : fillTest h L n g j = true) (start : g ≤ (sums (A \ E) id).card) :
    Covers p A f ((j+1 : ℤ)*L) (weight A f-(j+1 : ℤ)*L) := by
  simp only [fillTest,decide_eq_true_eq] at test
  obtain ⟨short,enough,slots,ample,none⟩ := test
  have levels := box.levels
  have occ (w : ℕ) := occupied_level (w := w) box (slots.trans_le low)
  by_cases one : L = 1
  · obtain ⟨S,sub,u,seed,eq,top,_,_⟩ := level_complete box (empty_subset _) start
      (by simp only [card_empty]; omega) enough none
    have sa : S ⊆ A := sub.trans sdiff_subset
    have wt := weight_mono box.nn sa
    exact seed_complete box.diagram sa box.nn seed
      (fun i hi _ => by have := box.hi i hi; omega) (by omega) top
  obtain ⟨x,hx,h₁⟩ := occ (w := 1) (by omega) levels
  have xa := box.part hx
  by_cases two : L = 2
  · obtain ⟨S,sub,u,seed,eq,top,_,_⟩ := level_complete box (singleton_subset_iff.mpr hx) start
      (by rw [card_singleton]; omega) enough none
    have sa : S ⊆ A := sub.trans sdiff_subset
    have wt := weight_mono box.nn sa
    have xx : x ∉ S := fun h => (mem_sdiff.mp (sub h)).2 (mem_singleton_self _)
    have cov := Coverage.extend seed xx (box.diagram _ xa) (by omega)
    exact seed_complete box.diagram (insert_subset xa sa) box.nn cov
      (fun i hi _ => by have := box.hi i hi; omega) (by rw [weight_insert xx]; omega) top
  have three : L = 3 := by omega
  obtain ⟨y,hy,h₂⟩ := occ (w := 2) (by omega) (by omega)
  have ya := box.part hy
  have xy : x ≠ y := by intro eq; rw [eq] at h₁; omega
  obtain ⟨S,sub,u,seed,eq,top,_,_⟩ := level_complete box
    (insert_subset hx (singleton_subset_iff.mpr hy)) start
    (by rw [card_pair xy]; omega) enough none
  have sa : S ⊆ A := sub.trans sdiff_subset
  have wt := weight_mono box.nn sa
  have xx : x ∉ S := fun h => (mem_sdiff.mp (sub h)).2 (mem_insert_self _ _)
  have yy : y ∉ insert x S := fun h =>
    (mem_sdiff.mp (sub ((mem_insert.mp h).resolve_left xy.symm))).2 (by simp)
  have cov := Coverage.extend seed xx (box.diagram _ xa) (by omega)
  have wider := Coverage.extend cov yy (box.diagram _ ya) (by omega)
  exact seed_complete box.diagram (insert_subset ya (insert_subset xa sa)) box.nn wider
    (fun i hi _ => by have := box.hi i hi; omega)
    (by rw [weight_insert yy,weight_insert xx]; omega) top

#print axioms level_complete
#print axioms low_seed

end Arxiv.«2612.03591».Threshold
