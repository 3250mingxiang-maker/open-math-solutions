/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Terminal
public import Overhead
public import Sliced
public import Triples

/-!
# The endpoint argument for set sizes from 300 to 499
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Packing

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A : Finset G} {f : G → G × ℤ} {q : ℕ} [NeZero q] {p : G →+ ZMod q}
  {B : ℤ} {h : ℕ}

set_option maxHeartbeats 1600000

theorem affordable_rows (hm : 300 ≤ A.card) (ht : A.card < 500)
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (hk : h = Nat.card p.ker) (cap : KernelBounds h (zeros A f))
    (size : Affordable A.card h (zeros A f) B)
    (cover : Covers p A f B (weight A f-B)) :
    h/2 = zeros A f ∧ ∃ u, FullRows A f h u := by
  have pos : 0 < h := hk.symm ▸ Nat.card_pos
  have cp := cap
  rw [hk] at cp
  have upper := upper_of_covered onto ha crit align cp cover
  rw [← hk] at upper
  obtain ⟨R,P,J,chart⟩ := make_chart ha align hk
  have nn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (align.2.1 i hi).1
  have eqW := chart_weight nn chart
  obtain ⟨slim,loss⟩ := affordable_limit size upper chart.cheap eqW
  let u := depthAt A.card h
  obtain ⟨early,deep,wide,late⟩ := depth_bounds pos slim (show u = _ from rfl)
  obtain ⟨room,bound⟩ := deep_room cap.1 chart.lower early
  have dense := chart_dense chart room (deep_deficit room bound loss)
  have maxi := final_depth slim chart.upper loss
  have top : h ≤ 23 := by
    by_contra! high
    obtain ⟨lt,miss⟩ := initial_omissions slim cap.1 chart.lower loss
    have cov := triple_start hm high wide slim deep maxi chart
      (chart_dense chart lt miss) dense onto hk ha align cap.1
    have up := upper_of_covered onto ha crit align cp cov
    rw [← hk] at up
    have fee := (subtract_cost up chart.cheap eqW le_rfl).1
    have neg := triple_excluded (by omega : 250 ≤ A.card) cap slim (by omega)
    have : 0 ≤ 2*(h : ℤ)*J := by positivity
    omega
  have cut := slicer hm ht pos top
  have final := slice_cover onto hk cap.1 ha align cut chart dense maxi
  have endpt := upper_of_covered onto ha crit align cp final
  rw [← hk] at endpt
  obtain ⟨tiny,sat,small⟩ := narrow_again (by omega) cap slim cut.upper cut.last endpt
    chart.cheap eqW
  have filled := chart_dense chart room (deep_exact bound small)
  refine ⟨sat,u,pos,by omega,.inl ⟨by omega,by omega,late,fun i hi => ?_⟩,chart.cap,fun v hv => ?_⟩
  · exact (Nat.mul_le_mul_left h (chart_bound chart i hi)).trans maxi
  · have := chart_upto chart filled hv
    have := initial_capacity chart.positive chart.cap v
    omega

theorem affordable_finish (hm : 300 ≤ A.card) (ht : A.card < 500)
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (size : Affordable A.card (Nat.card p.ker) (zeros A f) B)
    (cover : Covers p A f B (weight A f-B)) : Saturated p A f := by
  obtain ⟨sat,u,data⟩ := affordable_rows hm ht ha crit onto align rfl cap size cover
  exact finish_filled ha align cap sat data

#print axioms affordable_rows
#print axioms affordable_finish

end Arxiv.«2612.03591».Threshold
