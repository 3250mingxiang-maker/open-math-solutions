/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Collisions

/-!
# Turning ordered complementary pairs into two different subsets
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [DecidableEq G] {D : Finset G}
  {f : G → G × ℤ} {y z : G × ℤ}

def overlaps (D : Finset G) (f : G → G × ℤ) (z : G × ℤ) :=
  D.image f ∩ D.image (fun i => z-f i)

def diagonal (D : Finset G) (f : G → G × ℤ) (z : G × ℤ) :=
  (D.image f).filter (fun y => y+y = z)

theorem off_diagonal (hy : y ∈ overlaps D f z \ diagonal D f z) :
    ∃ i j : G, ({i,j} : Finset G) ∈ reps D f z ∧ f i = y ∧ f j = z-y := by
  obtain ⟨hm,ne⟩ := mem_sdiff.mp hy
  obtain ⟨left,right⟩ := mem_inter.mp hm
  obtain ⟨i,hi,ei⟩ := mem_image.mp left
  obtain ⟨j,hj,ej⟩ := mem_image.mp right
  have he : f j = z-y := by rw [← ej,sub_sub_cancel]
  have sum : y+f j = z := eq_sub_iff_add_eq.mp ej.symm
  have sep : i ≠ j := by
    rintro rfl
    exact ne (mem_filter.mpr ⟨left,by rwa [ei] at sum⟩)
  exact ⟨i,j,mem_reps.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hj),
    by rw [sum_pair sep,ei,sum]⟩,ei,he⟩

theorem pair_lemma (inj : Set.InjOn f D)
    (room : (D.image f ∪ D.image (fun i => z-f i)).card +
      (diagonal D f z).card+3 ≤ 2*D.card) :
    2 ≤ (reps D f z).card := by
  have ic : Set.InjOn (fun i => z-f i) D :=
    fun _ hi _ hj e => inj hi hj (sub_right_injective e)
  have eq := card_inter_add_card_union (D.image f) (D.image (fun i => z-f i))
  rw [card_image_of_injOn inj,card_image_of_injOn ic] at eq
  let V := overlaps D f z \ diagonal D f z
  have count : 3 ≤ V.card := by
    have lo := le_card_sdiff (diagonal D f z) (overlaps D f z)
    unfold V overlaps at *
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < V.card by omega)
  have more : 0 < ((V.erase y).erase (z-y)).card := by
    have := pred_card_le_card_erase (a := z-y) (s := V.erase y)
    have hsize := card_erase_of_mem hy
    omega
  obtain ⟨w,hw⟩ := card_pos.mp more
  obtain ⟨ne,hw⟩ := mem_erase.mp hw
  obtain ⟨ne',hw⟩ := mem_erase.mp hw
  obtain ⟨i,j,hij,hi,hj⟩ := off_diagonal hy
  obtain ⟨k,l,hkl,hk,_⟩ := off_diagonal hw
  refine one_lt_card.mpr ⟨_,hij,_,hkl,?_⟩
  intro same
  have mem : k ∈ ({i,j} : Finset G) := by rw [same]; exact mem_insert_self _ _
  rcases mem_insert.mp mem with e|e
  · exact ne' (hk.symm.trans ((congrArg f e).trans hi))
  · exact ne (hk.symm.trans ((congrArg f (mem_singleton.mp e)).trans hj))

#print axioms off_diagonal
#print axioms pair_lemma

end Arxiv.«2612.03591».Threshold
