/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ShiftExtend
public import MovingRows
public import ExpandWidth

/-!
# Starting a symmetric interval with two variable families
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z : ℕ} {l u v t : ℤ}

def widthCost (L k : ℕ) := k*L+1-2^k

theorem run_shifts (box : Strip p A E f h L) (inside : X ⊆ E)
    (ways : FreeShift p A X f l l) (size : n ≤ X.card)
    (test : canExpand h L n z k = true) (early : l ≤ B) :
    Covers p A f (((B+widthCost L k : ℕ)) : ℤ)
      (weight A f-(((B+widthCost L k : ℕ)) : ℤ)) := by
  simp only [canExpand,decide_eq_true_eq] at test
  obtain ⟨_,top,tall,small,dense,room⟩ := test
  refine spread_width (w := 1) (k := k) (j := z) box dense top room inside ways (by omega)
    (by omega) (by omega) (by omega) (by simpa using tall) ?_ (by simpa using small) (by omega)
  have hc : (k : ℤ)*L+1-2^k ≤ (widthCost L k : ℤ) := by
    unfold widthCost
    have ht : ((k*L+1 : ℕ) : ℤ)-((2^k : ℕ) : ℤ) ≤ ((k*L+1-2^k : ℕ) : ℤ) := by omega
    push_cast at ht
    exact ht
  push_cast
  linarith

theorem pair_families (box : Strip p A E f h L) (sa : S ⊆ A) (ta : T ⊆ A)
    (left : Moving p S X f l n) (right : Moving p T Y f u m)
    (xe : X ⊆ E) (ye : Y ⊆ E) (dis : Disjoint S T)
    (many : h+2 ≤ n+m) (cost : (S ∩ E).card + (T ∩ E).card ≤ X.card+Y.card+j) :
    ∃ V ⊆ E, FreeShift p A V f (l+u) (l+u) ∧ E.card ≤ V.card+j := by
  have hit := moving_join left right dis (by rwa [← box.size])
  have xx : X ∪ Y ⊆ (S ∪ T) ∩ E :=
    subset_inter (union_subset_union left.sub right.sub) (union_subset xe ye)
  refine restore_shifts box (union_subset sa ta) xx ?_ hit
  rw [union_inter_distrib_right,card_union_of_disjoint (Disjoint.mono left.sub right.sub dis)]
  exact (card_union_le _ _).trans cost

#print axioms run_shifts
#print axioms pair_families

end Arxiv.«2612.03591».Threshold
