/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RoundedRows
public import ThreeHeights
public import CrossedAt

/-!
# Using a third row only in the odd case
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

theorem rounded_seed (box : Strip p A E f h L) (sub : D ⊆ E)
    (levels : 2 ≤ L) (thick : 2 ≤ h)
    (many : L*(h/2)+1+h%2 < D.card) :
    Prepared p D f 1 (((2+h%2 : ℕ) : ℤ)*L) ((h : ℤ)*L) := by
  let I := Ioc 0 (L : ℤ)
  have inside (i : G) (hi : i ∈ D) : (f i).2 ∈ I :=
    mem_Ioc.mpr ⟨box.tall _ (sub hi),box.hi _ (box.part (sub hi))⟩
  have he : I.card = L := by simp [I]
  rw [card_eq_sum_card_fiberwise (f := fun i => (f i).2) inside] at many
  obtain ⟨v,hv,u,hu,ne,both⟩ := rounded_counts I
    (fun w => (D.filter fun i => (f i).2 = w).card)
    (by omega) thick (by rw [he]; exact many)
  obtain ⟨vl,vr⟩ := mem_Ioc.mp hv
  obtain ⟨ul,ur⟩ := mem_Ioc.mp hu
  rcases both with cross | ⟨odd,cnt,t,ht,tv,tu,third⟩
  · obtain ⟨S,ss,a,b,cov,wide,lo,up⟩ := crossed_at box sub vl vr ul ur ne cross
    have le := Nat.mul_le_mul_right L (show 2 ≤ 2+h%2 by omega)
    refine ⟨S,ss,a,b,cov,wide,lo.trans ?_,up⟩
    exact_mod_cast le
  rw [odd]
  let S := D.filter fun i => (f i).2 = v
  let T := D.filter fun i => (f i).2 = u
  have ss : S ⊆ D := filter_subset _ _
  have ts : T ⊆ D := filter_subset _ _
  obtain ⟨R,rs,size⟩ := exists_subset_card_eq third
  have vs (i : G) (hi : i ∈ S) : (f i).2 = v := (mem_filter.mp hi).2
  have ut (i : G) (hi : i ∈ T) : (f i).2 = u := (mem_filter.mp hi).2
  have zr (i : G) (hi : i ∈ R) : (f i).2 = t := (mem_filter.mp (rs hi)).2
  have dis : Disjoint S T := disjoint_left.mpr fun _ si ti => ne ((vs _ si).symm.trans (ut _ ti))
  have sep : Disjoint R (S ∪ T) := by
    apply disjoint_left.mpr
    intro i ri ii
    rcases mem_union.mp ii with si | ti
    · exact tv ((zr i ri).symm.trans (vs i si))
    exact tu ((zr i ri).symm.trans (ut i ti))
  simpa using three_heights box sub vr ur (mem_Ioc.mp ht).2 ss ts
    (rs.trans (filter_subset _ _)) vs ut zr cnt (row_limit box (ss.trans sub) vl vs)
    (row_limit box (ts.trans sub) ul ut) size dis sep

#print axioms rounded_seed

end Arxiv.«2612.03591».Threshold
