/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LocalSeed
public import ShortStop
public import Reach

/-!
# The sharp estimates from size 500 and both conclusions at orders from 124,749
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

theorem from_500 : FromSize 500 := by
  refine from_generation (by decide) ?_
  intro G _ _ _ A hm ha gen
  by_cases high : 1000 ≤ A.card
  · exact from_1000 G A high ha
  by_cases crit : Critical A
  case neg => exact outside crit
  obtain ⟨C,way,hc,q,p,L,hq,onto,hl,short,box⟩ :=
    short_stop ha hm (by omega) (budget (by omega) crit) gen
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient A p
  obtain ⟨B,size,start⟩ := local_start way.1 hc (by omega) ha onto align hl short
    (fun i hi => (hf i).trans_le (box i hi))
  have cap := headroom ha align
  have final := local_restore way hc ha onto align cap size start
  have sat := row_finish hm ha crit onto align cap
    (safe_criteria hm (card_le_card way.1) cap size) final
  exact settled onto ha align sat (by omega)

theorem above_124749 : Above 124749 := size_cut from_500 (by decide) (by decide)

theorem target_124749 (G : Type) [AddCommGroup G] [Fintype G] (le : 124749 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_124749 G (by decide) le

theorem erdos_olson_threshold_124749 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      124749 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_124749 G le)).1 A

theorem subocz_conjecture_124749 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 124749 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_124749 G le)).2.1

#print axioms from_500
#print axioms above_124749
#print axioms target_124749
#print axioms erdos_olson_threshold_124749
#print axioms subocz_conjecture_124749

end Arxiv.«2612.03591».Threshold
