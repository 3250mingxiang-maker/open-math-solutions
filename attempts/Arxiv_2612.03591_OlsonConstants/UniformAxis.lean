/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import UniformSlope
public import Improve

/-!
# A variable slope from an axis of maximum height
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Growth Moment

section
open AddSubgroup
open scoped Pointwise

variable {B : Type} [AddCommGroup B] [DecidableEq B]
  {E : Finset B} {w : B →+ ℤ} {L c : ℕ} {g d : B}

variable {X R K : ℕ}

theorem uniform_words (rate : 0 < R) (good : goodSlope X R K = true) (zero : 0 ∈ E) (sym : ∀ x ∈ E, -x ∈ E)
    (gen : AddSubgroup.closure (E : Set B) = ⊤) (size : X*c ≤ 10000*E.card)
    (pos : 0 < L) (hc : 0 < c) (big : R*c ≤ 20000*L*Nat.card w.ker)
    (onto : Function.Surjective w) (band : ∀ x ∈ E, |w x| ≤ L)
    (hg : g ∈ E) (top : w g = L) (r : ℕ) :
    10000*r*(R*c) ≤ 100000000*(r • E).card + R*(K*c) := by
  classical
  let d := g+g
  have ht : w d = 2*L := by simp [d,top,two_mul]
  let Q := B ⧸ zmultiples d
  let π := QuotientAddGroup.mk' (zmultiples d)
  have per := quotient_axis d
  have order : Nat.card Q = Nat.card w.ker*(2*L) :=
    cylinder_order (by push_cast; exact ht) (by omega) onto
  have upper : R*c ≤ 10000*Nat.card Q := by rw [order]; nlinarith
  have rp := Nat.mul_pos rate hc
  let : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype Q := Fintype.ofFinite Q
  let P := E.image π
  let S := E.filter (fun x => x+d ∈ E)
  let T := S.image π
  have count : E.card ≤ P.card + T.card := projection_count ht pos per band
  have data : Projection P T 0 := by
    refine ⟨mem_image.mpr ⟨0,zero,map_zero _⟩,?_,
      projected_generators (QuotientAddGroup.mk'_surjective _) gen,
      image_subset_image (filter_subset _ _),?_,by simp,by simp⟩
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
  have signT : ∀ x ∈ T, -x ∈ T := by
    intro x hx
    obtain ⟨y,hy,rfl,h⟩ := twice x hx
    refine mem_image.mpr ⟨-(y+d),mem_filter.mpr ⟨sym _ h,?_⟩,?_⟩
    · rw [show -(y+d)+d = -y by abel]
      exact sym _ hy
    · have hd : π d = 0 := (per _).mpr ⟨1,one_smul ℤ _⟩
      rw [map_neg,map_add,hd,add_zero]
  have := uniform_lift_slope data signT (by omega : X*c ≤ 10000*(P.card+T.card))
    (by rwa [← Nat.card_eq_fintype_card]) good r
  omega

end

section
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {D : Finset G}
  {e : G → ℤ} {c L : ℕ} {g : G}

variable {X R K : ℕ}

theorem uniform_axes (rate : 0 < R) (good : goodSlope X R K = true) (M : Model (D : Set G) e) (zero : 0 ∈ D) (sym : ∀ x ∈ D, -x ∈ D)
    (hz : e 0 = 0) (hs : ∀ x ∈ D, e (-x) = -e x)
    (hc : 0 < c) (size : X*c ≤ 10000*D.card)
    (pos : 0 < L) (band : ∀ x ∈ D, |e x| ≤ L) (hg : g ∈ D) (top : e g = L)
    (big : R*c ≤ 20000*L*Nat.card M.p.ker) (r : ℕ) (fit : 2*r*L < M.q) :
    10000*r*(R*c) ≤ 100000000*(r • D).card + R*(K*c) := by
  let E := inside D e
  let w := altitude (D : Set G) e
  have card : E.card = D.card := by
    have he : (axes D e).card = D.card :=
      card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    simpa only [one_nsmul,he] using inside_words D e 1
  have ez : 0 ∈ E := in_axes.mpr ⟨zero,hz.symm⟩
  have es : ∀ x ∈ E, -x ∈ E := by
    intro x hx
    obtain ⟨h,eq⟩ := in_axes.mp hx
    apply in_axes.mpr
    change -x.val.1 ∈ D ∧ -x.val.2 = e (-x.val.1)
    exact ⟨sym _ h,by rw [hs _ h,eq]⟩
  have cap : R*c ≤ 20000*L*Nat.card w.ker := by rw [horizontal M]; exact big
  have bound (x) (hx : x ∈ E) : |w x| ≤ L := by
    obtain ⟨h,eq⟩ := in_axes.mp hx
    change |x.val.2| ≤ _
    rw [eq]
    exact band _ h
  let a : pairs (D : Set G) e := ⟨(g,e g),axis e hg⟩
  have ha : a ∈ E := in_axes.mpr ⟨hg,rfl⟩
  have hit : w a = L := top
  have low := uniform_words rate good ez es (axes_top D e) (by rw [card]; exact size)
    pos hc cap (heights_onto M) bound ha hit r
  rw [← lift_word_count M band fit,← inside_words D e]
  exact low

end

#print axioms uniform_words
#print axioms uniform_axes

end Arxiv.«2612.03591».Lift
