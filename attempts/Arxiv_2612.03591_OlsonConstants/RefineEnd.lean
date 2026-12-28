/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Several
public import LastTest
public import PairTighten
public import TripleTighten

/-!
# Soundness of any finite sequence of endpoint improvements
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A : Finset G} {f : G → G × ℤ} {q : ℕ} {p : G →+ ZMod q}
  {m h a n u r R P j J : ℕ} {B : ℤ}

set_option maxHeartbeats 1200000

theorem one_refinement (test : tryDepth m h a r J u (tighten m h a n) = true)
    (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (cap : 2*a ≤ h) (bound : zeros A f ≤ a) (le : m ≤ A.card) :
    ∃ B, tighten m h a n B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [tryDepth,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨early,inside⟩,test⟩ := test
  obtain ⟨lt,step⟩ := moved_depth inside low fit
  have dense := chart_dense chart lt step
  rcases test with ⟨pair,next⟩ | ⟨triple,next⟩
  · exact ⟨_,next,pair_tighten onto hk cap bound le ha align pair pos low fit chart dense⟩
  have thin : j/(R-1) ≤ J/(r-1) :=
    (Nat.div_le_div_right fit).trans (Nat.div_le_div_left (by omega) (by omega))
  have sparse := chart_dense chart (show 1 < R by omega) thin
  exact ⟨_,next,triple_tighten triple pos low fit chart sparse dense onto hk ha align bound le⟩

theorem repaired {s k t : ℕ}
    (test : repairTest h r J s k t B (tighten m h a n) = true)
    (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (cover : Covers p A f B (weight A f-B)) :
    ∃ B, tighten m h a n B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [repairTest,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨early,pos,up,plenty,overlap,_⟩,next⟩ := test
  have thin : j/(R-s) ≤ J/(r-s) :=
    (Nat.div_le_div_right fit).trans (Nat.div_le_div_left (by omega) (by omega))
  have sparse := chart_dense chart (show s < R by omega) thin
  obtain ⟨hp,_,_,I,hr,eq⟩ := align
  have inj : Set.InjOn f A := by
    intro i hi j hj e
    apply injective_signs ha I hi hj
    rw [← eq]
    exact congrArg Prod.fst e
  have new := several_pairs chart sparse hk onto hp inj Subset.rfl pos
    (t := t) (by omega) rfl rfl (by omega)
  exact ⟨_,next,mend hp cover new overlap⟩

theorem explored (test : explore m h a r J B (tighten m h a n) = true)
    (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (cap : 2*a ≤ h) (bound : zeros A f ≤ a) (le : m ≤ A.card)
    (cover : Covers p A f B (weight A f-B)) :
    ∃ B, tighten m h a n B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [explore,Bool.or_eq_true] at test
  rcases test with (first|second)|many
  · exact one_refinement first pos low fit chart onto hk ha align cap bound le
  · exact one_refinement second pos low fit chart onto hk ha align cap bound le
  obtain ⟨s,_,list⟩ := List.any_eq_true.mp many
  obtain ⟨k,_,check⟩ := List.any_eq_true.mp list
  exact repaired check low fit chart onto hk ha align cover

theorem endpoint_sequence [NeZero q] (large : 96 ≤ A.card)
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (hk : h = Nat.card p.ker)
    (cap : KernelBounds h (zeros A f)) (half : 2*a ≤ h)
    (bound : zeros A f ≤ a) (le : m ≤ A.card) (test : tighten m h a n B = true)
    (cover : Covers p A f B (weight A f-B)) :
    h/2 = zeros A f ∧ ∃ u, FullRows A f h u := by
  have pos : 0 < h := hk.symm ▸ Nat.card_pos
  have cp := cap
  rw [hk] at cp
  have nn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (align.2.1 i hi).1
  obtain ⟨R,P,j,chart⟩ := make_chart ha align hk
  have eq := chart_weight nn chart
  have upper {D : ℤ} (cov : Covers p A f D (weight A f-D)) :
      Upper A.card h (zeros A f) (weight A f) D := by
    rw [hk]
    exact upper_of_covered onto ha crit align cp cov
  have done {D : ℤ} (proof : finalTest m h a D = true)
      (cov : Covers p A f D (weight A f-D)) :
      h/2 = zeros A f ∧ ∃ u, FullRows A f h u := by
    obtain ⟨top,sat,loss⟩ := final_bound le bound half pos (upper cov) chart.cheap eq proof
    exact ⟨sat,closed_rows large pos cap.1 chart top loss⟩
  induction n generalizing B with
  | zero => exact done test cover
  | succ n ih =>
    simp only [tighten,Bool.or_eq_true] at test
    rcases test with final | step
    · exact done final cover
    obtain ⟨_,fit⟩ := slack_bound le bound half pos (upper cover) chart.cheap eq
    obtain ⟨_,next,cov⟩ := explored step pos (low_height le bound pos chart.lower)
      fit chart onto hk ha align half bound le cover
    exact ih next cov

theorem endpoint_finish [NeZero q] (large : 96 ≤ A.card)
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (half : 2*a ≤ Nat.card p.ker) (bound : zeros A f ≤ a) (le : m ≤ A.card)
    (test : tighten m (Nat.card p.ker) a n B = true)
    (cover : Covers p A f B (weight A f-B)) : Saturated p A f := by
  obtain ⟨sat,u,data⟩ :=
    endpoint_sequence large ha crit onto align rfl cap half bound le test cover
  exact finish_filled ha align cap sat data

#print axioms one_refinement
#print axioms repaired
#print axioms explored
#print axioms endpoint_sequence
#print axioms endpoint_finish

end Arxiv.«2612.03591».Threshold
