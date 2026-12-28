/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Bands
public import Collisions

/-!
# An interval with two representations from at most nine omissions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} {A : Finset G} {f : G → G × ℤ}
  {u s t r d R P J h : ℕ}

theorem band_inside (lt : r+t ≤ s) : band A f r t ⊆ band A f 0 s := by
  intro i hi
  obtain ⟨ha,lo,up⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ha,by omega,by omega⟩

theorem separated (le : r+t ≤ d) : Disjoint (band A f r t) (band A f d t) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  omega

theorem choose_bands {j : ℤ} (lo : 2*(t : ℤ)+1 ≤ j) (hi : j ≤ 2*(s : ℤ)+1-2*t) :
    ∃ r d : ℕ, r+t ≤ d ∧ d+t ≤ s ∧ (r : ℤ)+d+t+1 = j := by
  refine ⟨(j-s-1).toNat,(j-(j-s-1).toNat-t-1).toNat,?_⟩
  omega

variable [AddCommGroup G] [Fintype G] [DecidableEq G]
  {q : ℕ} {p : G →+ ZMod q}

theorem cross (chart : Chart A f h R P J) (dense : Dense A f h u 9)
    (hk : h = Nat.card p.ker) (onto : Function.Surjective p)
    (hp : Compatible p A f) (inj : Set.InjOn f A) (interval : s ≤ u) (plenty : 20 ≤ t*h) :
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
    have first := band_count chart dense (by omega : r+t ≤ u)
    have second := band_count chart dense (up.trans interval)
    omega

#print axioms band_inside
#print axioms separated
#print axioms choose_bands
#print axioms cross

end Arxiv.«2612.03591».Threshold
