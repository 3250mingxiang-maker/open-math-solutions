/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Fill

/-!
# Meeting two intervals of full fibres

The two choices for an appended term are disjoint as families of
index sets. Thus the meeting point of two intervals of singly covered
fibres is doubly covered.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {A : Finset ι} {f : ι → G × ℤ} {q : ℕ} {p : G →+ ZMod q}
  {i j : ι} {a b W : ℤ}

theorem overlap (h : Fills p A f a b) (hi : i ∉ A)
    (hp : p (f i).1 = ((f i).2 : ZMod q)) (nn : 0 ≤ (f i).2) :
    Covers p (insert i A) f (a+(f i).2) b := by
  intro v hl hu x hx
  rw [reps_insert hi,Prod.mk_sub_mk]
  have he : p (x-(f i).1) = ((v-(f i).2 : ℤ) : ZMod q) := by
    rw [map_sub,hx,hp,Int.cast_sub]
  exact Nat.add_le_add (h v (by omega) hu x hx)
    (h _ (by omega) (by omega) _ he)

theorem kernel_shift (h : Fills p A f a b) (hi : i ∉ A)
    (hp : p (f i).1 = 0) (hz : (f i).2 = 0) :
    Covers p (insert i A) f a b := by
  have h' := overlap h hi (by simpa [hz] using hp) (by omega)
  simpa [hz] using h'

structure Complete (p : G →+ ZMod q) (A : Finset ι) (f : ι → G × ℤ) (W : ℤ) : Prop where
  all : Fills p A f 0 W
  twice : Covers p A f 1 (W-1)

theorem two_ones (h : Fills p A f 0 0) (hi : i ∉ A) (hj : j ∉ insert i A)
    (hp : p (f i).1 = ((f i).2 : ZMod q)) (hp' : p (f j).1 = ((f j).2 : ZMod q))
    (hu : (f i).2 = 1) (hv : (f j).2 = 1) :
    Complete p (insert j (insert i A)) f 2 := by
  have first : Fills p (insert i A) f 0 1 := by
    simpa [hu] using h.extend hi hp (by omega)
  constructor
  · convert first.extend hj hp' (by omega) using 1
    omega
  · convert overlap first hj hp' (by omega) using 1 <;> omega

theorem Complete.extend (h : Complete p A f W) (hi : i ∉ A)
    (hp : p (f i).1 = ((f i).2 : ZMod q)) (nn : 0 ≤ (f i).2) (le : (f i).2 ≤ W) :
    Complete p (insert i A) f (W+(f i).2) := by
  refine ⟨h.all.extend hi hp (by omega),?_⟩
  obtain ⟨old,new⟩ := append h.twice hi hp
  have middle := overlap h.all hi hp nn
  intro v hl hu
  by_cases lo : v ≤ W-1
  · exact old v hl lo
  by_cases up : 1+(f i).2 ≤ v
  · exact new v up (by omega)
  exact middle v (by omega) (by omega)

#print axioms overlap
#print axioms kernel_shift
#print axioms two_ones
#print axioms Complete.extend

end Arxiv.«2612.03591».Coverage
