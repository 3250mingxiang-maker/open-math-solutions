/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RegularTests
public import Trail
public import Near

/-!
# Restoring an interval with a linear allowance for its cost
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

variable {a c d : ℕ} {C : Finset G}

theorem linear_room (low : d ≤ k) (le : k ≤ c)
    (less : a ≤ betterCap h) (test : withinFee m h k d B = true) :
    ∀ v ≥ c, (linearRoom d v : ℤ) < (v : ℤ)^2-Fee h a c B := by
  simp only [withinFee,Bool.and_eq_true,decide_eq_true_eq] at test
  have fee := (fee_mono less better_half le B).trans_lt test.1
  intro v hv
  have dv := Nat.mul_le_mul_right v (low.trans (le.trans hv))
  have cmp : (d : ℤ)*k ≤ d*v := by exact_mod_cast Nat.mul_le_mul_left d (le.trans hv)
  rw [linearRoom,Nat.cast_sub dv]
  push_cast
  linarith

theorem linear_restore (way : Trail (linearRoom d) C A) (ha : IsZeroSumFree A)
    (onto : Function.Surjective p) (align : Oriented A p f)
    (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (low : d ≤ k) (le : k ≤ C.card) (test : withinFee m (Nat.card p.ker) k d B = true)
    (start : Covers p C f B (weight C f-B)) : Covers p A f B (weight A f-B) := by
  have less := oriented_cap ha align
  have steps := trail_chain way align
  obtain ⟨hp,nn,_,R,_,eq⟩ := align
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  exact recover steps onto start hp nn inj rfl le_rfl cap.1
    (show Fee (Nat.card p.ker) (zeros A f) C.card B ≤ _ from le_rfl)
    (fun _ hk _ => linear_room low le less test _ hk)

variable [NeZero q]

theorem finish_linear (hm : m ≤ A.card) (large : 96 ≤ A.card)
    (way : Trail (linearRoom d) C A) (ha : IsZeroSumFree A) (crit : Critical A)
    (onto : Function.Surjective p) (align : Oriented A p f)
    (low : d ≤ k) (le : k ≤ C.card) (test : withinFee m (Nat.card p.ker) k d B = true)
    (start : Covers p C f B (weight C f-B)) : Estimate A := by
  have cap := headroom ha align
  have final := linear_restore way ha onto align cap low le test start
  simp only [withinFee,Bool.and_eq_true] at test
  have sat := clear_finish large ha crit onto align cap better_half (oriented_cap ha align)
    hm test.2 final
  exact settled onto ha align sat (by omega)

#print axioms linear_room
#print axioms linear_restore
#print axioms finish_linear

end Arxiv.«2612.03591».Threshold
