/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Crossing

/-!
# Bounding the total omissions in two disjoint intervals
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Packing

variable {G : Type} {A : Finset G} {f : G → G × ℤ}
  {u s t r d R P J h z : ℕ}

theorem joint_count (chart : Chart A f h R P J) (dense : Dense A f h u z)
    (sep : r+t ≤ d) (up : d+t ≤ u) :
    2*(t*h) ≤ (band A f r t).card+(band A f d t).card+z := by
  have large := chart_upto chart dense up
  have left := initial_capacity chart.positive chart.cap r
  have middle := initial_capacity chart.positive chart.cap (r+t)
  have link := slot_deficit chart.cap (M := r+t)
    (z := (r+t)*h-low (exterior A f) (ht f) (r+t)) (by omega) d sep
  rw [low_decomposition,add_mul] at large
  rw [low_decomposition,add_mul] at link
  rw [low_decomposition,add_mul] at middle
  omega

variable [AddCommGroup G] [Fintype G] [DecidableEq G]
  {q : ℕ} {p : G →+ ZMod q}

theorem cross_tight (chart : Chart A f h R P J) (dense : Dense A f h u z)
    (hk : h = Nat.card p.ker) (onto : Function.Surjective p)
    (hp : Compatible p A f) (inj : Set.InjOn f A) (interval : s ≤ u) (plenty : z+2 ≤ t*h) :
    Covers p (band A f 0 s) f (2*t+1) (2*s+1-2*t) := by
  intro j lo hi x hx
  obtain ⟨r,d,sep,up,eq⟩ := choose_bands lo hi
  have hne : band A f 0 s ⊆ A := filter_subset _ _
  have hi' : Set.InjOn f (band A f 0 s) := fun _ h _ h' => inj (hne h) (hne h')
  refine reflected_pair (r := (r : ℤ)) (t := t) onto (x,j)
    (band_inside (by omega : r+t ≤ s)) (band_inside up) (separated sep) hi' ?_ ?_ ?_
  · intro i h
    obtain ⟨mem,low,high⟩ := band_bounds h
    exact ⟨low,high,hp i mem⟩
  · intro i h
    obtain ⟨mem,low,high⟩ := band_bounds h
    change (r : ℤ) < j-(f i).2 ∧ j-(f i).2 ≤ (r : ℤ)+t ∧
      p (x-(f i).1) = ((j-(f i).2 : ℤ) : ZMod q)
    refine ⟨by omega,by omega,?_⟩
    rw [map_sub,hx,hp i mem,Int.cast_sub]
  · rw [← hk]
    have both := joint_count chart dense sep (up.trans interval)
    omega

#print axioms joint_count
#print axioms cross_tight

end Arxiv.«2612.03591».Threshold
