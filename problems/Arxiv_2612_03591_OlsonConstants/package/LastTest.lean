/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Price
public import Terminal

/-!
# Complete initial rows from the final excess bound
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Packing

variable {m h u d R J a b : ℕ} {B : ℤ}

theorem last_room (hm : 96 ≤ m) (pos : 0 < h) (top : h ≤ 9)
    (deep : m ≤ 2*(u*h)+3*h) (high : h*R ≤ m+h)
    (tight : 2*h*J < m) (endpt : d ≤ R+J) :
    2*(d+5) ≤ h*u*(u+1) := by
  have lo : m ≤ 4*(u*h) := by omega
  have sq := Nat.mul_le_mul lo lo
  apply le_of_mul_le_mul_left _ pos
  nlinarith [Nat.mul_le_mul_right m hm,Nat.mul_le_mul_left h endpt]

variable {G : Type}
  {A : Finset G} {f : G → G × ℤ} {P : ℕ}

theorem closed_rows (hm : 96 ≤ A.card) (pos : 0 < h) (cap : 2*zeros A f ≤ h)
    (chart : Chart A f h R P J) (top : h ≤ 9) (tight : 2*h*J < A.card) :
    ∃ u, FullRows A f h u := by
  let u := depthAt A.card h
  obtain ⟨early,deep,_,_⟩ := depth_bounds pos (by omega) (show u = _ from rfl)
  obtain ⟨room,bound⟩ := deep_room cap chart.lower early
  have filled := chart_dense chart room (deep_exact bound tight)
  have four : 4 ≤ u := by
    by_contra! three
    have := Nat.mul_le_mul (show u ≤ 3 by omega) top
    nlinarith
  refine ⟨u,pos,by omega,.inr ⟨four,fun i hi =>
    last_room hm pos top deep chart.upper tight (chart_bound chart i hi)⟩,chart.cap,?_⟩
  intro v hv
  have := chart_upto chart filled hv
  have := initial_capacity chart.positive chart.cap v
  omega

#print axioms last_room
#print axioms closed_rows

end Arxiv.«2612.03591».Threshold
