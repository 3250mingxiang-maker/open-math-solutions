/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Crossed

/-!
# A specified pair of rows of sufficient total size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

theorem crossed_at (box : Strip p A E f h L) (sub : D ⊆ E)
    {v w : ℤ} (vl : 1 ≤ v) (vr : v ≤ L) (wl : 1 ≤ w) (wr : w ≤ L) (ne : v ≠ w)
    (both : h+2 ≤ (D.filter (fun i => (f i).2 = v)).card+(D.filter (fun i => (f i).2 = w)).card) :
    Prepared p D f 1 (2*L) ((h : ℤ)*L) := by
  let S := D.filter fun i => (f i).2 = v
  let V := D.filter fun i => (f i).2 = w
  have sd : S ⊆ D := filter_subset _ _
  have vs (i : G) (hi : i ∈ S) : (f i).2 = v := (mem_filter.mp hi).2
  have sc : S.card ≤ h := by
    have up := strip_slots (b := v.toNat-1) (w := v.toNat) box (sd.trans sub)
      (fun i hi => by rw [vs i hi]; omega)
    rw [show v.toNat-(v.toNat-1) = 1 by omega,one_mul] at up
    exact up
  change h+2 ≤ S.card+V.card at both
  obtain ⟨T,vt,size⟩ := exists_subset_card_eq (show h+2-S.card ≤ V.card by omega)
  have td : T ⊆ D := vt.trans (filter_subset _ _)
  have ws (i : G) (hi : i ∈ T) : (f i).2 = w := (mem_filter.mp (vt hi)).2
  have dis : Disjoint S T := disjoint_left.mpr fun i si ti => ne ((vs i si).symm.trans (ws i ti))
  have top : (S ∪ T) ⊆ D := union_subset sd td
  have sa := sub.trans box.part
  have cov : Covers p (S ∪ T) f (v+w) (v+w) := by
    intro j lo hi x hx
    refine reflected_pair (r := v-1) (t := 1) box.onto (x,j)
      (show S ⊆ S ∪ T from subset_union_left) (show T ⊆ S ∪ T from subset_union_right)
      dis (rect_inj box (top.trans sa)) ?_ ?_ ?_
    · intro i si
      exact ⟨by rw [vs _ si]; omega,by rw [vs _ si]; omega,box.diagram i (sa (sd si))⟩
    · intro i ti
      change v-1 < j-(f i).2 ∧ j-(f i).2 ≤ v-1+↑(1 : ℕ) ∧
        p (x-(f i).1) = ((j-(f i).2 : ℤ) : ZMod q)
      refine ⟨by rw [ws _ ti]; omega,by rw [ws _ ti]; omega,?_⟩
      rw [map_sub,hx,box.diagram _ (sa (td ti)),Int.cast_sub]
    · rw [← box.size,one_mul]
      omega
  refine ⟨S ∪ T,top,_,_,cov,by omega,by omega,?_⟩
  have cs : 2 ≤ S.card := by
    have up := strip_slots (b := w.toNat-1) (w := w.toNat) box (td.trans sub)
      (fun i hi => by rw [ws i hi]; omega)
    rw [show w.toNat-(w.toNat-1) = 1 by omega,one_mul] at up
    omega
  have cnt : (S.card : ℤ)+T.card = h+2 := by omega
  have x := (weight_of_range S f v v (fun i hi => ⟨(vs i hi).ge,(vs i hi).le⟩)).2
  have y := (weight_of_range T f w w (fun i hi => ⟨(ws i hi).ge,(ws i hi).le⟩)).2
  rw [weight_union f dis]
  nlinarith [mul_le_mul_of_nonneg_left vr (show 0 ≤ (S.card : ℤ)-1 by omega),
    mul_le_mul_of_nonneg_left wr (show 0 ≤ (T.card : ℤ)-1 by omega),
    congrArg (fun t => t*(L : ℤ)) cnt]

#print axioms crossed_at

end Arxiv.«2612.03591».Threshold
