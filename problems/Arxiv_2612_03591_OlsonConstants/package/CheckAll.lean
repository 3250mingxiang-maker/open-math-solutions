/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import AllTwo

/-!
# Applying the packed search to all elementary divisor types
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

open Bounds

def checkAll (n b k : ℕ) : Bool :=
  (types n).all fun f => quick f b k

theorem all_checked {G : Type*} [AddCommGroup G] [Fintype G]
    {k n b : ℕ} (hn : Fintype.card G = n) (proof : checkAll n b k = true)
    (A : Finset G) (size : A.card = k) : ¬ IsZeroSumFree A := by
  classical
  obtain ⟨f,h,ord,pf,⟨lab⟩⟩ := label_group G
  have mem : f ∈ types n := by
    rw [← hn,← h]
    exact get_decomposition pf ord (by have := divisor_count pf; omega)
      (fun a ha => (pf a ha).two_le)
  exact checked_quick lab h (List.all_eq_true.mp proof f mem) A size

theorem packed_target {G : Type*} [AddCommGroup G] [Fintype G] {n b : ℕ}
    (hn : Fintype.card G = n) (lo : 25 < n) (hi : n < 75)
    (checked : checkAll n b (candidate n+1) = true) : TargetExcluded G := by
  have no : ¬ Special (Fintype.card G) := by
    rintro ⟨_,s,hs,eq⟩
    rw [hn] at eq
    have : 2 ≤ s := by
      by_contra! bad
      rw [show s=1 by omega] at eq
      omega
    nlinarith
  intro A size
  unfold target at size
  rw [ite_eq_right (fun a => no a.1),hn] at size
  exact all_checked hn checked A size

#print axioms all_checked
#print axioms packed_target

end Arxiv.«2612.03591».Exhaust.Packed
