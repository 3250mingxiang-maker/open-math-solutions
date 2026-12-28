/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Cylinder

/-!
# Separating the two possible preimages after projection
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise

variable {B Q : Type} [AddCommGroup B] [AddCommGroup Q] [DecidableEq B] [DecidableEq Q]
  {w : B →+ ℤ} {d g : B} {π : B →+ Q} {L : ℕ} {E : Finset B}

omit [DecidableEq B] [DecidableEq Q] in
theorem lift_collision (height : w d = 2*L) (pos : 0 < L)
    (period : ∀ x, π x = 0 ↔ ∃ k : ℤ, k • d = x) {x y : B}
    (he : π x = π y) (hx : |w x| ≤ L) (hy : |w y| ≤ L) :
    x = y ∨ x+d = y ∨ y+d = x := by
  obtain ⟨k,hk⟩ := (period (x-y)).mp (by rw [map_sub,he,sub_self])
  have eq : k*(2*L) = w x-w y := by
    simpa only [map_zsmul,map_sub,zsmul_eq_mul,Int.cast_id,height] using congrArg w hk
  have h : |k| ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show (0 : ℤ) < 2*L by omega)
    have ab : |k| * (2*L) = |w x-w y| := by
      rw [← eq,abs_mul,abs_of_pos (show (0 : ℤ) < 2*L by omega)]
    rw [ab,one_mul]
    exact (abs_sub _ _).trans (by omega)
  rw [abs_le] at h
  rcases show k = -1 ∨ k = 0 ∨ k = 1 by omega with rfl | rfl | rfl
  · right; left
    simp only [neg_smul,one_smul] at hk
    rw [← sub_neg_eq_add,hk,sub_sub_cancel]
  · left
    rw [zero_smul] at hk
    exact sub_eq_zero.mp hk.symm
  · right; right
    rw [one_smul] at hk
    rw [hk]
    abel

theorem projection_count (height : w d = 2*L) (pos : 0 < L)
    (period : ∀ x, π x = 0 ↔ ∃ k : ℤ, k • d = x)
    (band : ∀ x ∈ E, |w x| ≤ L) :
    E.card ≤ (E.image π).card + ((E.filter fun x => x+d ∈ E).image π).card := by
  let S := E.filter fun x => x+d ∈ E
  have sub : S ⊆ E := filter_subset _ _
  have low (x : B) (hx : x ∈ S) : w x = -(L : ℤ) := by
    have hu := abs_le.mp (band _ (mem_filter.mp hx).2)
    rw [map_add,height] at hu
    have := abs_le.mp (band _ (sub hx))
    omega
  have first : Set.InjOn π S := by
    intro x hx y hy eq
    exact unique_short (M := 2*L) (by push_cast; exact height) (by omega) period eq
      (by rw [low x hx,low y hy,sub_self,abs_zero]; omega)
  have rest : Set.InjOn π ((E \ S : Finset B) : Set B) := by
    intro x hx y hy eq
    obtain ⟨ex,mx⟩ := mem_sdiff.mp hx
    obtain ⟨ey,my⟩ := mem_sdiff.mp hy
    rcases lift_collision height pos period eq (band _ ex) (band _ ey) with same|le|ge
    · exact same
    · exact (mx (mem_filter.mpr ⟨ex,le.symm ▸ ey⟩)).elim
    · exact (my (mem_filter.mpr ⟨ey,ge.symm ▸ ex⟩)).elim
  change E.card ≤ _ + (S.image π).card
  have hi : ((E \ S).image π).card ≤ (E.image π).card :=
    card_le_card (image_subset_image sdiff_subset)
  rw [card_image_of_injOn rest] at hi
  rw [card_image_of_injOn first]
  have := card_sdiff_add_card_eq_card sub
  omega

omit [DecidableEq B] in
theorem projected_generators (onto : Function.Surjective π)
    (gen : AddSubgroup.closure (E : Set B) = ⊤) :
    AddSubgroup.closure (E.image π : Set Q) = ⊤ := by
  let H := AddSubgroup.closure (E.image π : Set Q)
  have le : AddSubgroup.closure (E : Set B) ≤ H.comap π := by
    refine (AddSubgroup.closure_le _).mpr fun x hx => ?_
    exact AddSubgroup.subset_closure (show π x ∈ E.image π from mem_image_of_mem _ hx)
  rw [gen] at le
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := onto y
  exact le (show x ∈ (⊤ : AddSubgroup B) from trivial)

#print axioms lift_collision
#print axioms projection_count
#print axioms projected_generators

end Arxiv.«2612.03591».Lift
