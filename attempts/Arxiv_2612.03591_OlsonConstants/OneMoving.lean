/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ShiftedSeed
public import EarlyRun

/-!
# Varying one row after a bounded number of equal-height choices
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z : ℕ} {l u v t : ℤ}

theorem moving_after (box : Strip p A E f h L) (start : g ≤ (sums (A \ E) id).card)
    (avail : j = 0 ∨ 2*j-1+L*(h/2) ≤ E.card)
    (rich : L*(holes h (h-g) j+2)+2*j < E.card) :
    ∃ V ⊆ E, ∃ b : ℤ, b ≤ ((j+1)*L : ℕ) ∧ FreeShift p A V f b b ∧
      E.card ≤ V.card+(2*j+2) := by
  obtain ⟨S,sub,base,u,X,hit,_,ct,cost,tall,near⟩ := early_run box
    (empty_subset _) start j (by simpa using avail)
  have sa : S ⊆ A := sub.trans sdiff_subset
  have save : (S ∩ E).card ≤ 2*j := by
    have hz : A \ E ⊆ S \ E := fun i hi => mem_sdiff.mpr ⟨base hi,(mem_sdiff.mp hi).2⟩
    have limit := card_le_card hz
    have both := card_sdiff_add_card_inter S E
    rw [card_sdiff_of_subset box.part] at limit
    omega
  have remain : L*(holes h (h-g) j+2) < (E \ S).card := by
    have both := card_sdiff_add_card_inter E S
    rw [inter_comm] at both
    omega
  obtain ⟨w,_,hi,count⟩ := crowded box sdiff_subset remain
  let T := (E \ S).filter fun i => (f i).2 = w
  have td : T ⊆ E \ S := filter_subset _ _
  have te := td.trans sdiff_subset
  have row (i : G) (hi : i ∈ T) : (f i).2 = w := (mem_filter.mp hi).2
  change holes h (h-g) j+2 < T.card at count
  obtain ⟨Y,right,size⟩ := row_moving box (te.trans box.part) row (by omega)
  have dis : Disjoint S T := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (td b)).2 a
  obtain ⟨V,ve,ways,le⟩ := pair_families (j := 2*j+2) box sa (te.trans box.part)
    (fixed_moving hit cost) right (empty_subset _) (right.sub.trans te) dis (by omega)
    (by rw [inter_eq_left.mpr te,card_empty]; omega)
  refine ⟨V,ve,u+w,?_,ways,le⟩
  push_cast
  linarith

theorem after_seed (box : Strip p A E f h L) (start : g ≤ (sums (A \ E) id).card)
    (low : n ≤ E.card)
    (avail : j = 0 ∨ 2*j-1+L*(h/2) ≤ n)
    (rich : L*(holes h (h-g) j+2)+2*j < n)
    (test : canExpand h L (n-(2*j+2)) z k = true) :
    Covers p A f ((((j+1)*L+widthCost L k : ℕ)) : ℤ)
      (weight A f-((((j+1)*L+widthCost L k : ℕ)) : ℤ)) := by
  obtain ⟨V,part,l,le,ways,large⟩ := moving_after (j := j) box start (by omega) (by omega)
  exact run_shifts box part ways (by omega) test le

#print axioms moving_after
#print axioms after_seed

end Arxiv.«2612.03591».Threshold
