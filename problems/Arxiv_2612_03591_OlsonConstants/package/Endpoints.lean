/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Fill

/-!
# Three endpoint tests

After the integer interval has been constructed, the existence of a
single uniquely represented group element bounds its length and
gives the support lower bounds in Section 6 of effective.md.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
  {A : Finset ι} {f : ι → G × ℤ} {q : ℕ} [NeZero q] {p : G →+ ZMod q}
  {x : G} {W : ℤ}

omit [Finite G] in
theorem ends_limit (unique : (reps A (fun i => (f i).1) x).card = 1)
    (filled : Fills p A f 0 W) {r : ℤ} (hr : 1 ≤ r)
    (interior : Covers p A f r (W-r)) (hl : (q : ℤ)+r-1 ≤ W) : False := by
  let j : ℤ := (p x).val
  have hz : 0 ≤ j := Int.natCast_nonneg _
  have hj : j < q := by unfold j; exact_mod_cast (p x).val_lt
  have hx : p x = (j : ZMod q) := by unfold j; rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  by_cases h : r ≤ j
  · have he := (interior j h (by omega) x hx).trans (ordinary_count A f)
    omega
  · have hx' : p x = ((j+q : ℤ) : ZMod q) := by
      rw [Int.cast_add,Int.cast_natCast q,ZMod.natCast_self,add_zero,hx]
    have he := unique_height unique (filled j hz (by omega) x hx)
      (filled (j+q) (by omega) (by omega) x hx')
    omega

theorem ends_wide (unique : (reps A (fun i => (f i).1) x).card = 1)
    (onto : Function.Surjective p) (filled : Fills p A f 0 W)
    (interior : Covers p A f 3 (W-3)) :
    W ≤ (q : ℤ)+1 ∧ (W-1).toNat * Nat.card p.ker ≤
      (sums A (fun i => (f i).1)).card := by
  have he : W ≤ (q : ℤ)+1 := by
    by_contra! hw
    exact ends_limit unique filled (by decide) interior (by omega)
  refine ⟨he,?_⟩
  have h := (filled.restrict (l := 0) (u := W-2) le_rfl (by omega)).cost onto (by omega)
  rwa [show W-2+1-0 = W-1 by omega] at h

theorem ends_middle (unique : (reps A (fun i => (f i).1) x).card = 1)
    (onto : Function.Surjective p) (interior : Covers p A f 1 (W-1)) :
    W ≤ (q : ℤ) ∧ (W-1).toNat * Nat.card p.ker + 1 ≤
      (sums A (fun i => (f i).1)).card := by
  have h := interior.unique_gap unique
  exact ⟨by omega,interior_cost interior.fills onto (by omega)⟩

theorem ends_full (unique : (reps A (fun i => (f i).1) x).card = 1)
    (onto : Function.Surjective p) (filled : Fills p A f 0 W)
    (interior : Covers p A f 1 (W-1)) :
    W < (q : ℤ) ∧ (W+1).toNat * Nat.card p.ker ≤
      (sums A (fun i => (f i).1)).card := by
  have he : W < (q : ℤ) := by
    by_contra! hw
    exact ends_limit unique filled (by decide) interior (by omega)
  exact ⟨he,by simpa using filled.cost onto (by omega)⟩

#print axioms ends_limit
#print axioms ends_wide
#print axioms ends_middle
#print axioms ends_full

end Arxiv.«2612.03591».Coverage
