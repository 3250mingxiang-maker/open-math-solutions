/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ThirdRow

/-!
# Bounding the weight of a choice using three rows
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

theorem three_heights (box : Strip p A E f h L) (sub : D ⊆ E)
    (hi : v ≤ L) (bound : u ≤ L) (top : t ≤ L)
    (ss : S ⊆ D) (ts : T ⊆ D) (rs : R ⊆ D)
    (vs : ∀ i ∈ S, (f i).2 = v) (ut : ∀ i ∈ T, (f i).2 = u)
    (zr : ∀ i ∈ R, (f i).2 = t)
    (cnt : S.card+T.card = h+1) (sc : S.card ≤ h) (tc : T.card ≤ h)
    (size : R.card = 2) (dis : Disjoint S T) (sep : Disjoint R (S ∪ T)) :
    Prepared p D f 1 (3*L) ((h : ℤ)*L) := by
  have da := sub.trans box.part
  obtain ⟨X,left,xc⟩ := attained_row box (ss.trans da) vs
  obtain ⟨Y,right,yc⟩ := attained_row box (ts.trans da) ut
  obtain ⟨V,extra,vc⟩ := attained_row box (rs.trans da) zr
  have cov := third_row dis sep left right extra (by rw [← box.size]; omega) (by omega)
  refine ⟨_,union_subset rs (union_subset ss ts),_,_,cov,by omega,by omega,?_⟩
  rw [weight_union f sep,weight_union f dis,uniform_weight vs,uniform_weight ut,
      uniform_weight zr,size]
  have line : (S.card : ℤ)+T.card = h+1 := by omega
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ (S.card : ℤ)-1 by omega),
    mul_le_mul_of_nonneg_left bound (show 0 ≤ (T.card : ℤ)-1 by omega),
    congrArg (fun a => a*(L : ℤ)) line,top]

#print axioms three_heights

end Arxiv.«2612.03591».Threshold
