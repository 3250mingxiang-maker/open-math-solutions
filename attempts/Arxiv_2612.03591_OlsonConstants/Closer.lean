/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RouteEnd
public import RevisedEnd
public import Landings
public import ShortReach

/-!
# The sharp estimates from size 300 and both conclusions from order 44,849
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

theorem from_300 : FromSize 300 := by
  refine from_generation (by decide) ?_
  intro G _ _ _ A hm ha gen
  by_cases high : 500 ≤ A.card
  · exact from_500 G A high ha
  by_cases crit : Critical A
  case neg => exact outside crit
  obtain ⟨C,big,way,q,p,L,hq,onto,hl,short,box⟩ :=
    progress_stop (by omega) (by omega) ha (budget (by omega) crit) gen
  have hc : 119 ≤ C.card := by unfold landing at big; omega
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient A p
  obtain ⟨B,size,start⟩ := routed_start way.1 hc (by omega) ha onto align hl short
    (fun i hi => (hf i).trans_le (box i hi))
  have cap := headroom ha align
  have final := routed_restore way ha onto align cap size start
  have sat := affordable_finish hm (by omega) ha crit onto align cap
    ((size _ cap).1 _ hm (card_le_card way.1)) final
  exact settled onto ha align sat (by omega)

theorem above_44849 : Above 44849 := size_cut from_300 (by decide) (by decide)

theorem target_44849 (G : Type) [AddCommGroup G] [Fintype G] (le : 44849 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_44849 G (by decide) le

theorem erdos_olson_threshold_44849 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      44849 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_44849 G le)).1 A

theorem subocz_conjecture_44849 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 44849 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_44849 G le)).2.1

#print axioms from_300
#print axioms above_44849
#print axioms target_44849
#print axioms erdos_olson_threshold_44849
#print axioms subocz_conjecture_44849

end Arxiv.«2612.03591».Threshold
