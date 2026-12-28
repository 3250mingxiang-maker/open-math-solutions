/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ShiftedSeed
public import TwoLargest

/-!
# Varying both counts in the two most populated rows
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z : ℕ} {l u v t : ℤ}

theorem row_limit (box : Strip p A E f h L) (sub : S ⊆ E)
    (low : 1 ≤ u) (row : ∀ i ∈ S, (f i).2 = u) : S.card ≤ h := by
  have bound := strip_slots (b := u.toNat-1) (w := u.toNat) box sub
    (fun i hi => by rw [row _ hi]; omega)
  rwa [show u.toNat-(u.toNat-1) = 1 by omega,one_mul] at bound

theorem two_moving (box : Strip p A E f h L) (two : 2 ≤ L)
    (count : L*(h+3) < 2*E.card) :
    ∃ X ⊆ E, ∃ b : ℤ, b ≤ (2*L-1 : ℕ) ∧ FreeShift p A X f b b ∧ E.card ≤ X.card+4 := by
  let I := Ioc 0 (L : ℤ)
  have inside (i : G) (hi : i ∈ E) : (f i).2 ∈ I :=
    mem_Ioc.mpr ⟨box.tall _ hi,box.hi _ (box.part hi)⟩
  have he : I.card = L := by simp [I]
  rw [card_eq_sum_card_fiberwise (f := fun i => (f i).2) inside] at count
  obtain ⟨v,hv,w,hw,ne,both⟩ := two_large_counts I
    (fun z => (E.filter (fun i => (f i).2 = z)).card)
    (by omega) (h := h+2) (by rw [he]; exact count)
  obtain ⟨vl,vr⟩ := mem_Ioc.mp hv
  obtain ⟨wl,wr⟩ := mem_Ioc.mp hw
  let S := E.filter fun i => (f i).2 = v
  let T := E.filter fun i => (f i).2 = w
  have se : S ⊆ E := filter_subset _ _
  have te : T ⊆ E := filter_subset _ _
  have vs (i : G) (hi : i ∈ S) : (f i).2 = v := (mem_filter.mp hi).2
  have wt (i : G) (hi : i ∈ T) : (f i).2 = w := (mem_filter.mp hi).2
  have cs := row_limit box se vl vs
  have dt := row_limit box te wl wt
  have dis : Disjoint S T := disjoint_left.mpr fun i si ti => ne ((vs i si).symm.trans (wt i ti))
  change h+2+2 ≤ S.card+T.card at both
  obtain ⟨X,left,sx⟩ := row_moving box (se.trans box.part) vs (by omega)
  obtain ⟨Y,right,ty⟩ := row_moving box (te.trans box.part) wt (by omega)
  obtain ⟨V,ve,ways,size⟩ := pair_families (j := 4) box (se.trans box.part) (te.trans box.part)
    left right (left.sub.trans se) (right.sub.trans te) dis (by omega)
      (by rw [inter_eq_left.mpr se,inter_eq_left.mpr te]; omega)
  exact ⟨V,ve,v+w,by omega,ways,size⟩

theorem double_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (two : 2 ≤ L) (count : L*(h+3) < 2*n) (test : canExpand h L (n-4) z k = true) :
    Covers p A f (((2*L-1+widthCost L k : ℕ)) : ℤ)
      (weight A f-(((2*L-1+widthCost L k : ℕ)) : ℤ)) := by
  obtain ⟨X,part,l,le,ways,large⟩ := two_moving box two (by omega)
  exact run_shifts box part ways (by omega) test le

#print axioms row_limit
#print axioms two_moving
#print axioms double_seed

end Arxiv.«2612.03591».Threshold
