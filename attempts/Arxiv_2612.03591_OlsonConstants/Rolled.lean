/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import DoubleLifts
public import LiftSlope

/-!
# Counting words in a band that generates the whole group of lifts
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open AddSubgroup
open scoped Pointwise

variable {B : Type} [AddCommGroup B] [DecidableEq B]
  {E : Finset B} {w : B →+ ℤ} {L c : ℕ} {g d : B}

omit [DecidableEq B] in
theorem inject_nat (pos : 0 < w d) : Function.Injective (fun i : ℕ => i • d) := by
  intro i j he
  have hw : (i : ℤ)*w d = j*w d := by
    simpa only [map_nsmul,nsmul_eq_mul] using congrArg w he
  exact_mod_cast mul_right_cancel₀ pos.ne' hw

theorem rolled_words (zero : 0 ∈ E) (sym : ∀ x ∈ E, -x ∈ E)
    (gen : AddSubgroup.closure (E : Set B) = ⊤) (size : 19*c ≤ 10*E.card)
    (pos : 0 < L) (hc : 0 < c) (big : 13*c ≤ 10*L*Nat.card w.ker)
    (onto : Function.Surjective w) (band : ∀ x ∈ E, |w x| ≤ L)
    (hg : g ∈ E) (top : w g = L) (r : ℕ) :
    26*r*c ≤ 10*(r • E).card + 11*c := by
  classical
  let d := g+g
  have ht : w d = 2*L := by simp [d,top,two_mul]
  let Q := B ⧸ zmultiples d
  let π := QuotientAddGroup.mk' (zmultiples d)
  have per := quotient_axis d
  have order : Nat.card Q = Nat.card w.ker*(2*L) :=
    cylinder_order (by push_cast; exact ht) (by omega) onto
  have grow : 26*c ≤ 10*Nat.card Q := by rw [order]; nlinarith
  let : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype Q := Fintype.ofFinite Q
  let P := E.image π
  let S := E.filter (fun x => x+d ∈ E)
  let T := S.image π
  have count : E.card ≤ P.card + T.card := projection_count ht pos per band
  have data : Projection P T c := by
    refine ⟨mem_image.mpr ⟨0,zero,map_zero _⟩,?_,
      projected_generators (QuotientAddGroup.mk'_surjective _) gen,
      image_subset_image (filter_subset _ _),?_,by omega,by
        rwa [← Nat.card_eq_fintype_card]⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨_,sym _ hy,map_neg _ _⟩
    · have hs : -g ∈ S := mem_filter.mpr ⟨sym _ hg,by
        rw [show -g+d = g by unfold d; abel]
        exact hg⟩
      exact ⟨_,mem_image_of_mem _ hs⟩
  have twice (y : Q) (hy : y ∈ T) : ∃ x ∈ E, π x = y ∧ x+d ∈ E := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,(mem_filter.mp hx).1,rfl,(mem_filter.mp hx).2⟩
  have many : mixed P T r ≤ (r • E).card :=
    count_switched_words π d (inject_nat (show 0 < w d by omega)) ((per _).mpr ⟨1,one_smul ℤ _⟩)
      (fun _ h => mem_image.mp h) twice r
  have := lift_slope data r
  omega

#print axioms inject_nat
#print axioms rolled_words

end Arxiv.«2612.03591».Lift
