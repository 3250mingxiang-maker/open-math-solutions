/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Reserve
public import BlockCover
public import Halves

/-!
# The lighter of two disjoint blocks gives a seed in tall rectangles
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E R D : Finset G} {f : G → G × ℤ} {h L t : ℕ}

omit [DecidableEq G] in
theorem rect_cap (box : Strip p A E f h L) (sub : D ⊆ A) (j : ℕ) :
    (D.filter fun i => ht f i = j).card ≤ h := by
  rw [box.size]
  refine (card_le_card ?_).trans (level_capacity box.diagram box.inj (j : ℤ))
  intro i hi
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  have := box.nn i (sub hi)
  unfold ht at e
  exact mem_filter.mpr ⟨sub hi,by omega⟩

theorem long_blocks (box : Strip p A E f h L) (sub : D ⊆ A) (ht' : 1 ≤ t)
    (le : t ≤ L) (lo : ∀ i ∈ D, t ≤ (f i).2) (surplus : L*h+4*h+7 ≤ 2*D.card) :
    ∃ S ⊆ D, ∃ l u : ℤ, Covers p S f l u ∧ (t : ℤ) ≤ u-l+1 ∧
      2*(weight S f-u) ≤ weight A f ∧ l ≤ 2*L := by
  have bounds (i : G) (hi : i ∈ D) : t ≤ ht f i ∧ ht f i ≤ L := by
    have := lo i hi
    have := box.hi i (sub hi)
    unfold ht
    omega
  obtain ⟨s,st,sl,first,last⟩ := surplus_cut bounds (rect_cap box sub) ht' le surplus
  let S := firstPart D (ht f) s
  have ss : S ⊆ D := filter_subset _ _
  have sr : D \ S ⊆ D := sdiff_subset
  have both : weight S f + weight (D \ S) f ≤ weight A f := by
    rw [← weight_union f disjoint_sdiff]
    exact weight_mono box.nn ((union_subset ss sr).trans sub)
  by_cases light : 2*weight S f ≤ weight A f
  · have hh : ∀ i ∈ S, (t : ℤ) ≤ (f i).2 ∧ (f i).2 ≤ s := by
      intro i hi
      have high : ht f i ≤ s := (mem_filter.mp hi).2
      unfold ht at high
      exact ⟨lo i (ss hi),by omega⟩
    have hs := ss.trans sub
    have cov := block_cover box.onto (fun i hi => box.diagram i (hs hi))
      (rect_inj box hs) hh (t/2) (by
        rw [← box.size,show ((s : ℤ)-t+1).toNat = s+1-t by omega]
        exact first)
    exact ⟨S,ss,_,_,cov,by omega,by omega,by omega⟩
  · have hh : ∀ i ∈ D \ S, (s : ℤ)+1 ≤ (f i).2 ∧ (f i).2 ≤ L := by
      intro i hi
      obtain ⟨hd,hm⟩ := mem_sdiff.mp hi
      have high : ¬ ht f i ≤ s := fun h => hm (mem_filter.mpr ⟨hd,h⟩)
      unfold ht at high
      exact ⟨by omega,box.hi i (sub hd)⟩
    have hs := sr.trans sub
    have cov := block_cover box.onto (fun i hi => box.diagram i (hs hi))
      (rect_inj box hs) hh (t/2) (by
        rw [← box.size,show ((L : ℤ)-(s+1)+1).toNat = L-s by omega]
        exact last)
    have ns : s < L := by
      by_contra! he
      have eq : firstPart D (ht f) s = D := filter_true_of_mem (fun i hi =>
        (bounds i hi).2.trans he)
      rw [eq,Finset.sdiff_self,card_empty] at last
      omega
    exact ⟨D \ S,sr,_,_,cov,by omega,by omega,by omega⟩

theorem tall_seed (box : Rectangle p A E f h L) (high : 11 ≤ L ∨ L = 10 ∧ 48 ≤ h) :
    EndpointSize h A.card (2*L) ∧ Covers p A f (2*L) (weight A f-2*L) := by
  obtain ⟨R,sub,i,mem,light,reach,lo,up⟩ :=
    reserve_exists (show 0 < L by omega) (enough_weight box.toStrip)
  have tall := box.tall i mem
  have small := box.hi i (box.part mem)
  have eq : (ht f i : ℤ) = (f i).2 := Int.toNat_of_nonneg (by omega)
  obtain ⟨S,ss,l,u,seed,hi,cost,top⟩ :=
    long_blocks (D := E \ R) (t := ht f i) box.toStrip (sdiff_subset.trans box.part)
      (by omega) (by omega) (fun j h => by rw [eq]; exact up j h)
      (after_reserve box high sub light)
  have sh : 10*(L : ℤ)*h < 13*A.card := by exact_mod_cast box.short
  constructor
  · refine ⟨by omega,fun _ => ?_,fun h64 => ?_⟩
    · nlinarith
    · have : (64 : ℤ) ≤ h := by omega
      nlinarith [mul_le_mul_of_nonneg_left this (Int.natCast_nonneg L)]
  · exact seed_reserved box.diagram (ss.trans (sdiff_subset.trans box.part)) box.nn
      seed (sub.trans box.part) (Disjoint.mono_left ss sdiff_disjoint)
      (fun j hj => by have := lo j hj; omega) (by omega) box.hi cost top

#print axioms rect_cap
#print axioms long_blocks
#print axioms tall_seed

end Arxiv.«2612.03591».Threshold
