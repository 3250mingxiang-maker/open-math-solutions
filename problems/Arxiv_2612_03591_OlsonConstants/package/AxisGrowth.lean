/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import AxisSigns
public import Rolled

/-!
# Switching gives the growth bound for short words back in the original group
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {D : Finset G}
  {e : G → ℤ} {c L : ℕ} {g : G}

theorem axes_growth (M : Model (D : Set G) e) (zero : 0 ∈ D) (sym : ∀ x ∈ D, -x ∈ D)
    (hz : e 0 = 0) (hs : ∀ x ∈ D, e (-x) = -e x)
    (hc : 0 < c) (size : 19*c ≤ 10*D.card)
    (pos : 0 < L) (band : ∀ x ∈ D, |e x| ≤ L) (hg : g ∈ D) (top : e g = L)
    (big : 13*c ≤ 10*L*Nat.card M.p.ker) (r : ℕ) (fit : 2*r*L < M.q) :
    26*r*c ≤ 10*(r • D).card + 11*c := by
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
  have cap : 13*c ≤ 10*L*Nat.card w.ker := by rw [horizontal M]; exact big
  have bound (x) (hx : x ∈ E) : |w x| ≤ L := by
    obtain ⟨h,eq⟩ := in_axes.mp hx
    change |x.val.2| ≤ _
    rw [eq]
    exact band _ h
  let a : pairs (D : Set G) e := ⟨(g,e g),axis e hg⟩
  have ha : a ∈ E := in_axes.mpr ⟨hg,rfl⟩
  have hit : w a = L := top
  have low := rolled_words ez es (axes_top D e) (by rw [card]; exact size)
    pos hc cap (heights_onto M) bound ha hit r
  rw [← lift_word_count M band fit,← inside_words D e]
  exact low

#print axioms axes_growth

end Arxiv.«2612.03591».Lift
