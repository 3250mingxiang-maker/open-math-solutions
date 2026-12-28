/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LongerSlope
public import Improve

/-!
# An expansion rate of 2.85 in the absence of the longer progression
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

section
open AddSubgroup
open scoped Pointwise

variable {B : Type} [AddCommGroup B] [DecidableEq B]
  {E : Finset B} {w : B →+ ℤ} {L c : ℕ} {g d : B}

theorem longer_words (zero : 0 ∈ E) (sym : ∀ x ∈ E, -x ∈ E)
    (gen : AddSubgroup.closure (E : Set B) = ⊤) (size : 19*c ≤ 10*E.card)
    (pos : 0 < L) (hc : 0 < c) (big : 57*c ≤ 40*L*Nat.card w.ker)
    (onto : Function.Surjective w) (band : ∀ x ∈ E, |w x| ≤ L)
    (hg : g ∈ E) (top : w g = L) (r : ℕ) :
    171*r*c ≤ 60*(r • E).card + 95*c := by
  classical
  let d := g+g
  have ht : w d = 2*L := by simp [d,top,two_mul]
  let Q := B ⧸ zmultiples d
  let π := QuotientAddGroup.mk' (zmultiples d)
  have per := quotient_axis d
  have order : Nat.card Q = Nat.card w.ker*(2*L) :=
    cylinder_order (by push_cast; exact ht) (by omega) onto
  have upper : 57*c ≤ 20*Nat.card Q := by rw [order]; nlinarith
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
  have := longer_lift_slope data (by rwa [← Nat.card_eq_fintype_card]) r
  omega

end

section
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {D : Finset G}
  {e : G → ℤ} {c L : ℕ} {g : G}

theorem longer_axes (M : Model (D : Set G) e) (zero : 0 ∈ D) (sym : ∀ x ∈ D, -x ∈ D)
    (hz : e 0 = 0) (hs : ∀ x ∈ D, e (-x) = -e x)
    (hc : 0 < c) (size : 19*c ≤ 10*D.card)
    (pos : 0 < L) (band : ∀ x ∈ D, |e x| ≤ L) (hg : g ∈ D) (top : e g = L)
    (big : 57*c ≤ 40*L*Nat.card M.p.ker) (r : ℕ) (fit : 2*r*L < M.q) :
    171*r*c ≤ 60*(r • D).card + 95*c := by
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
  have cap : 57*c ≤ 40*L*Nat.card w.ker := by rw [horizontal M]; exact big
  have bound (x) (hx : x ∈ E) : |w x| ≤ L := by
    obtain ⟨h,eq⟩ := in_axes.mp hx
    change |x.val.2| ≤ _
    rw [eq]
    exact band _ h
  let a : pairs (D : Set G) e := ⟨(g,e g),axis e hg⟩
  have ha : a ∈ E := in_axes.mpr ⟨hg,rfl⟩
  have hit : w a = L := top
  have low := longer_words ez es (axes_top D e) (by rw [card]; exact size)
    pos hc cap (heights_onto M) bound ha hit r
  rw [← lift_word_count M band fit,← inside_words D e]
  exact low

end

open scoped Pointwise
open Threshold

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {ε a t r e y u z α d v : ℝ}

def Longer (C : Finset G) : Prop :=
  ∃ (q : ℕ) (p : G →+ ZMod q) (L : ℕ),
    0 < q ∧ Function.Surjective p ∧ 1 ≤ L ∧ 40*L*Nat.card p.ker < 57*C.card ∧
    ∀ i ∈ C, |signedPhase p i| ≤ (L : ℤ)

theorem longer_expansion (data : Threshold.Shape C Z) (bad : ¬ Longer C)
    (he : 0 < ε) (ha : 0 < a) (limit : ε ≤ 0.26*a)
    (moves : ∀ x ∈ directions C, (boundary Z x : ℝ) ≤ ε*Z.card)
    (peak : Peak Z a) (first : ε ≤ t) (allow : 2*t ≤ 3.1*a) :
    Expansion (directions C) C.card 2.85 0.556 ε t := by
  let D := directions C
  have sub : C ⊆ D := fun _ h => mem_directions.mpr (.inr (.inl h))
  have gen : AddSubgroup.closure (D : Set G) = ⊤ := by
    have h := AddSubgroup.closure_mono (show (C : Set G) ⊆ D from sub)
    rw [data.gen] at h
    exact top_unique h
  obtain ⟨e,M,fit⟩ := radius_from_peak gen data.nonempty he ha limit moves peak allow
  have short (x : G) (hx : x ∈ D) : 2 * |e x| < M.q := by
    have := fit x hx 1 (by simpa using first)
    rw [← Int.natCast_natAbs]
    omega
  obtain ⟨zero,sign⟩ := axes_signs M (zero_direction C) symmetric_directions short
  obtain ⟨L,positive,bound,g,hg,top⟩ := high_axis M symmetric_directions sign
  have big : 57*C.card ≤ 40*L*Nat.card M.p.ker := by
    by_contra! lt
    exact bad ⟨M.q,M.p,L,M.pos,M.onto,positive,lt,fun i hi => by
      rw [← axes_signed M short _ (sub hi)]
      exact bound _ (sub hi)⟩
  intro j hj
  have hfit : 2*j*L < M.q := by simpa [top] using fit g hg j hj
  have hb := longer_axes M (zero_direction C) symmetric_directions zero sign
    data.positive data.wide positive bound hg top big j hfit
  have hr : 171*(j : ℝ)*C.card ≤ 60*((j • D).card : ℝ)+95*C.card := by exact_mod_cast hb
  change _ ≤ ((j • D).card : ℝ)
  nlinarith [Nat.cast_nonneg (α := ℝ) C.card]

#print axioms longer_words
#print axioms longer_axes
#print axioms longer_expansion

end Arxiv.«2612.03591».Lift
