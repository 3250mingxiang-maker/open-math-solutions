/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ReturnPath
public import Conclusion

/-!
# Induction from sizes 96 through 999 and the local geometry
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth

def InitialSizes : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G), 96 ≤ A.card → A.card < 1000 → IsZeroSumFree A → Estimate A

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}

theorem proper_order (proper : AddSubgroup.closure (A : Set G) ≠ ⊤) :
    2*(sums A id).card ≤ Fintype.card G := by
  let L := AddSubgroup.closure (A : Set G)
  obtain ⟨x,hx⟩ : ∃ x, x ∉ L := by
    by_contra! all
    exact proper (top_unique (fun x _ => all x))
  have sub : (A : Set G) ⊆ L := AddSubgroup.subset_closure
  have dis : Disjoint (sums A id) (shift (sums A id) x) := by
    rw [disjoint_left]
    intro y hy hs
    have e := L.sub_mem (sum_in_group L sub hy) (sum_in_group L sub (mem_shift.mp hs))
    exact hx (by simpa using e)
  have h := card_le_univ (sums A id ∪ shift (sums A id) x)
  rwa [card_union_of_disjoint dis,shift_card,← two_mul] at h

theorem induction_step (progressions : ShortProgressions)
    (seeds : IntervalSeeds) (ends : TightEnds)
    (prior : ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E], Prior E A.card (sums A id).card)
    (ha : IsZeroSumFree A) (hm : 1000 ≤ A.card) : Estimate A := by
  by_cases gen : AddSubgroup.closure (A : Set G) = ⊤
  · exact generated_estimate progressions seeds ends (prior G) ha gen hm
  let L := AddSubgroup.closure (A : Set G)
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨B,he,hb,hM,hgen⟩ := restrict_to L AddSubgroup.subset_closure ha
  have pr : Prior L B.card (sums B id).card := by rw [he]; exact (prior L).weaken hM
  have res := (generated_estimate progressions seeds ends pr hb (hgen le_rfl)
    (by omega)).1.trans hM
  rw [he] at res
  have hn := proper_order gen
  have high : A.card*A.card ≤ Fintype.card G := by omega
  exact ⟨res, fun _ => .inl (by
    have h : A.card*(A.card+1) ≤ 2*Fintype.card G := by
      nlinarith [Nat.mul_le_mul_right A.card hm]
    omega)⟩

theorem all_sizes (initial : InitialSizes)
    (progressions : ShortProgressions) (seeds : IntervalSeeds) (ends : TightEnds)
    (hm : 96 ≤ A.card) (ha : IsZeroSumFree A) : Estimate A := by
  suffices ∀ m : ℕ, 96 ≤ m → ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E],
      ∀ B : Finset E, B.card = m → IsZeroSumFree B → Estimate B from
    this A.card hm G A rfl ha
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro lower E _ _ _ B he hb
    by_cases lt : m < 1000
    · exact initial E B (by omega) (by omega) hb
    by_cases critical : Critical B
    case neg => exact outside critical
    refine induction_step progressions seeds ends ?_ hb (by omega)
    intro F _ _ _
    refine ⟨fun _ => Fifth.support_fifth,?_⟩
    intro D hd hD hf
    have ht := budget (by omega) critical
    have hs := (ih D.card (by omega) (by omega) F D rfl hf).1
    rw [he] at hD ht ⊢
    nlinarith [Nat.mul_le_mul hD.le hD.le,show D.card*D.card ≤ 2*(sums D id).card by omega]

theorem above (initial : InitialSizes)
    (progressions : ShortProgressions) (seeds : IntervalSeeds) (ends : TightEnds) :
    Bounds.Above 4558 := by
  intro E _ _ _ B he hb
  classical
  have h := all_sizes initial progressions seeds ends he hb
  exact ⟨h.1.trans (card_le_univ _),h.2⟩

theorem both (direct : Bounds.RangeExcluded 48 323) (middle : Bounds.RangeExcluded 324 4557)
    (initial : InitialSizes)
    (progressions : ShortProgressions) (seeds : IntervalSeeds) (ends : TightEnds) :
    (∀ (E : Type) [AddCommGroup E] [Fintype E] (B : Finset E),
      Real.sqrt (2 * Fintype.card E) ≤ B.card → ¬ IsZeroSumFree B) ∧
    (∀ (E : Type) [AddCommGroup E] [Fintype E],
      olsonConstant E ≤ olsonConstant (ZMod (Fintype.card E))) := by
  have analytic := above initial progressions seeds ends
  exact ⟨Bounds.erdos_of_inputs direct middle analytic,Bounds.subocz_of_inputs direct middle analytic⟩

#print axioms proper_order
#print axioms induction_step
#print axioms all_sizes
#print axioms above
#print axioms both

end Arxiv.«2612.03591».Threshold
