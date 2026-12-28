/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import DownTo
public import SizeCut

/-!
# The sharp support and odd order alternatives from size 1,000
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

theorem from_1000 : FromSize 1000 := by
  refine from_generation (by decide) ?_
  intro G _ _ _ A high ha gen
  by_cases crit : Critical A
  case neg => exact outside crit
  have hm : 1000 ≤ A.card := by omega
  have t := budget (by omega) crit
  have room := card_le_univ (sums A id)
  have order := (Fifth.support_fifth ha).trans (Nat.mul_le_mul_left 5 room)
  obtain ⟨B,sub,top,above,hgen,loss⟩ := reach_upper hm ha gen t room
    (show 0+A.card=A.card by omega) (by omega) (w := 0) (by omega) (launch_zero hm)
  have hb : IsZeroSumFree B := fun _ h => ha _ (h.trans sub)
  obtain ⟨C,hc,lo,r,Z,win⟩ := descend hm t room order hb hgen (by omega) top loss
    (ample_start hm above loss) (bottom_cost high t)
  exact window_estimate Lift.all_progressions all_seeds all_endpoints ha crit hm
    (hc.trans sub) lo win

theorem through_tail : Above 499499 := size_cut from_1000 (by decide) (by decide)

theorem tail_target (G : Type) [AddCommGroup G] [Fintype G] (le : 499499 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut through_tail G (by decide) le

theorem tail_erdos_olson_threshold :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      499499 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (tail_target G le)).1 A

theorem tail_subocz_conjecture :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 499499 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (tail_target G le)).2.1

#print axioms from_1000
#print axioms through_tail
#print axioms tail_target
#print axioms tail_erdos_olson_threshold
#print axioms tail_subocz_conjecture

end Arxiv.«2612.03591».Threshold
