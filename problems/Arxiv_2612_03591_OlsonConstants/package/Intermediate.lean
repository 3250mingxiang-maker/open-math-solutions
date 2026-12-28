/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FourChoices

/-!
# Validating the endpoints for three to ten levels
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] {q : ℕ}
  {p : G →+ ZMod q} {A E : Finset G} {f : G → G × ℤ} {h L : ℕ}

set_option maxHeartbeats 1200000

theorem intermediate_weight (box : Rectangle p A E f h L) (large : 3 ≤ L) :
    ((h : ℤ)+6)*L-4 ≤ weight A f := by
  have h₁ := more_levels box large
  have h₂ := box.count
  have h₃ := box.short
  rw [mul_assoc] at h₃
  have h₄ := box.large
  have count : (179 : ℤ) ≤ E.card := by omega
  have pos : 0 < (h : ℤ) := by exact_mod_cast box.pos
  apply le_of_mul_le_mul_left _ pos
  by_cases low : L = 3
  · subst L
    norm_num only [Nat.cast_ofNat]
    by_cases big : 86 ≤ h
    · have step : 2065*(h : ℤ) ≤ 1000*E.card := by omega
      have hh : (86 : ℤ) ≤ h := by omega
      nlinarith [box.packed,mul_self_le_mul_self (by positivity) step,
        mul_le_mul_of_nonneg_right step pos.le]
    · have hh : (h : ℤ) ≤ 85 := by omega
      nlinarith [box.packed,mul_self_le_mul_self (by decide) count,
        mul_le_mul_of_nonneg_right count pos.le,mul_le_mul_of_nonneg_right hh pos.le]
  have h₅ := Nat.mul_le_mul_right h (show 4 ≤ L by omega)
  have h₆ : 688*(L : ℤ)*h ≤ 1000*E.card := by
    exact_mod_cast (show 688*L*h ≤ 1000*E.card by rw [mul_assoc]; omega)
  have h₇ : (2000000 : ℤ)*((h : ℤ)+6) ≤ 688*(688*L*h+(1000 : ℤ)*h) := by
    exact_mod_cast (show 2000000*(h+6) ≤ 688*(688*L*h+1000*h) by rw [mul_assoc 688 L]; omega)
  have h₈ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₇
    (Int.natCast_nonneg L)) pos.le
  have h₉ := mul_le_mul_of_nonneg_right h₆ pos.le
  nlinarith [box.packed,mul_self_le_mul_self (by positivity) h₆]

theorem reserve_four [Fintype G] [DecidableEq G] (box : Rectangle p A E f h L)
    (large : 3 ≤ L) (few : L ≤ 10) :
    ∃ R ⊆ E, R.card = L-4 ∧ ∀ i ∈ R, (f i).2 ≤ 4 := by
  let low := E.filter (fun i => (f i).2 ≤ 4)
  have sub : low ⊆ E := filter_subset _ _
  have ca : E \ low ⊆ A := sdiff_subset.trans box.part
  have high : (E \ low).card ≤ (L-4)*h := by
    rw [← card_image_of_injOn (rect_inj box.toStrip ca),box.size]
    apply slot_count (r := 4) box.onto
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨he,hn⟩ := mem_sdiff.mp hi
    have : 4 < (f i).2 := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨he,h⟩))
    have := box.hi _ (ca hi)
    exact ⟨by omega,by omega,box.diagram _ (ca hi)⟩
  rw [card_sdiff_of_subset sub,Nat.sub_mul] at high
  have steps := Nat.mul_le_mul_right h few
  have n := more_levels box large
  have h1 := box.large
  have h2 := box.short
  rw [mul_assoc] at h2
  obtain ⟨R,sr,eq⟩ := exists_subset_card_eq (show L-4 ≤ low.card by omega)
  exact ⟨R,sr.trans sub,eq,fun _ hi => (mem_filter.mp (sr hi)).2⟩

theorem intermediate_cover [Fintype G] [DecidableEq G]
    (box : Rectangle p A E f h L) (large : 3 ≤ L) (few : L ≤ 10) :
    Covers p A f (5*L-gains L 2) (weight A f-(5*L-gains L 2)) := by
  obtain ⟨R,hr,eq,small⟩ := reserve_four box large few
  obtain ⟨S,sub,l,u,seed,width,lo,up⟩ :=
    add_choices box large few 2 (D := E \ R) sdiff_subset
      (by rw [card_sdiff_of_subset hr]; omega)
  have gain := gains_two large
  have hw := intermediate_weight box large
  have half := mul_le_mul_of_nonneg_right
    (show 2*((h/2 : ℕ) : ℤ) ≤ (h : ℤ) by omega) (Int.natCast_nonneg L)
  have wt := (weight_of_range R f 1 4 (fun i hi => ⟨box.tall i (hr hi),small i hi⟩)).1
  rw [mul_one,eq] at wt
  refine seed_reserved box.diagram (sub.trans (sdiff_subset.trans box.part)) box.nn seed
    (hr.trans box.part) (Disjoint.mono_left sub sdiff_disjoint) ?_ ?_ box.hi ?_ ?_
  · intro i hi
    have := small i hi
    have := box.hi i (box.part (hr hi))
    split at gain <;> omega
  · split at gain <;> omega
  · norm_num only [Nat.cast_ofNat] at up
    have : 2 ≤ gains L 2 := by split at gain <;> omega
    nlinarith
  · norm_num only [Nat.cast_ofNat] at lo
    omega

theorem intermediate_seed [Fintype G] [DecidableEq G]
    (box : Rectangle p A E f h L) (large : 3 ≤ L) (few : L ≤ 10) (high : 720 ≤ A.card) :
    EndpointSize h A.card (5*L-gains L 2) ∧
      Covers p A f (5*L-gains L 2) (weight A f-(5*L-gains L 2)) := by
  have hh := long_side box large few high
  have gain := gains_two large
  exact ⟨⟨by split at gain <;> omega,by omega,by split at gain <;> omega⟩,
    intermediate_cover box large few⟩

#print axioms intermediate_weight
#print axioms reserve_four
#print axioms intermediate_cover
#print axioms intermediate_seed

end Arxiv.«2612.03591».Threshold
