/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PaidRoute
public import Closer

/-!
# The estimates from size 250 and both conclusions from order 31,124
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A C : Finset G} {q : ℕ} [NeZero q] {p : G →+ ZMod q}
  {f : G → G × ℤ} {m k B : ℕ}

theorem finish_paid (hm : m ≤ A.card) (large : 96 ≤ A.card)
    (way : Route C A) (ha : IsZeroSumFree A) (crit : Critical A)
    (onto : Function.Surjective p) (align : Oriented A p f)
    (low : 26 ≤ k) (le : k ≤ C.card) (test : repaid m (Nat.card p.ker) k B = true)
    (start : Covers p C f B (weight C f-B)) : Estimate A := by
  have cap := headroom ha align
  have final := paid_restore way ha onto align cap low le test start
  have top := card_le_card way.1
  simp only [repaid,Bool.and_eq_true] at test
  have sat := endpoint_finish large ha crit onto align cap better_half (oriented_cap ha align)
    (show max m k ≤ A.card by omega) test.2 final
  exact settled onto ha align sat (by omega)

theorem finish_pack (hm : 141 ≤ A.card) (ht : A.card < 300)
    (way : Route C A) (hc : 80 ≤ C.card) (ha : IsZeroSumFree A)
    (crit : Critical A) (step : Lift.Progression C) : Estimate A := by
  obtain ⟨q,p,L,hq,onto,hl,short,box⟩ := step
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient A p
  obtain ⟨k,B,low,le,test,start⟩ := pack_start way.1 hc ht ha onto align hl short
    (fun i hi => (hf i).trans_le (box i hi))
  exact finish_paid hm (by omega) way ha crit onto align (by omega) le test start

theorem from_250 : FromSize 250 := by
  refine from_generation (by decide) ?_
  intro E _ _ _ D hm ha gen
  by_cases top : 300 ≤ D.card
  · exact from_300 E D top ha
  by_cases crit : Critical D
  case neg => exact outside crit
  obtain ⟨C,big,way,found⟩ := progress_stop hm (by omega) ha (budget (by omega) crit) gen
  exact finish_pack (by omega) (by omega) way (by unfold landing at big; omega) ha crit found

theorem above_31124 : Above 31124 := size_cut from_250 (by decide) (by decide)

theorem target_31124 (G : Type) [AddCommGroup G] [Fintype G] (le : 31124 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_31124 G (by decide) le

theorem erdos_olson_threshold_31124 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      31124 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_31124 G le)).1 A

theorem subocz_conjecture_31124 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 31124 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_31124 G le)).2.1

#print axioms finish_paid
#print axioms finish_pack
#print axioms from_250
#print axioms above_31124
#print axioms target_31124
#print axioms erdos_olson_threshold_31124
#print axioms subocz_conjecture_31124

end Arxiv.«2612.03591».Threshold
