/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Buffer

/-!
# Converting a support bound into an explicit order cutoff
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Bounds

variable {s d n : ℕ}

theorem order_cut (start : Start d) (hs : 1000 ≤ s) (hd : d ≤ 5*s*s)
    (hn : (s-1)*s ≤ 2*n+2) : Above n := by
  intro E _ _ _ B he hb
  classical
  by_cases le : s ≤ B.card
  · have h := after_buffer start hb (by omega) (by nlinarith [Nat.mul_le_mul le le])
    exact ⟨h.1.trans (card_le_univ _),h.2⟩
  have k : B.card ≤ s-1 := by omega
  have k' : B.card+1 ≤ s := by omega
  have ht := Nat.mul_le_mul k k'
  have hl := Nat.mul_le_mul k k
  have h : (s-1)*(s-1)+(s-1) = (s-1)*s := by
    conv => rhs; rhs; rw [← Nat.sub_add_cancel (show 1 ≤ s by omega)]
    rw [mul_add,mul_one]
  exact ⟨by omega,fun _ => .inl (by omega)⟩

theorem from_cut (h : Above n) (G : Type) [AddCommGroup G] [Fintype G]
    (min : 4558 ≤ n) (le : n ≤ Fintype.card G) : TargetExcluded G :=
  large_target (min.trans le) (h G le)

theorem fifth_cut : Above 30439502 :=
  order_cut (s := 7803) fifth_start (by decide) (by decide) (by decide)

#print axioms order_cut
#print axioms from_cut
#print axioms fifth_cut

end Arxiv.«2612.03591».Threshold
