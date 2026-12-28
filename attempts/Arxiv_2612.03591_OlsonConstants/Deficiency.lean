/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Distances

/-!
# Iterating the quadratic estimate for the number of missing sums
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {d d' h j c : ℕ}

theorem power_margin (le : 20 ≤ j) : (40*(j+1))*(40*(j+1)) < 2^j := by
  induction j,le using Nat.le_induction with
  | base => decide
  | succ j le ih =>
    rw [pow_succ]
    nlinarith

theorem deficiency_zero (large : 500 ≤ c) (small : 2*h ≤ 3*c)
    (bound : (h+2^(c/25))*d ≤ h*h) : d = 0 := by
  have le : h ≤ 40*(c/25+1) := by omega
  have hi := (Nat.mul_le_mul le le).trans_lt (power_margin (by omega))
  by_contra! hd
  have too := Nat.mul_le_mul_left (h+2^(c/25)) (show 1 ≤ d by omega)
  omega

def turns (c : ℕ) := if c < 1000 then 15 else c/25

def factor (h : ℕ) : ℕ → ℕ
  | 0 => h+1
  | j+1 => factor h j * factor h j / h

theorem factor_step (pos : 0 < h)
    (before : factor h j*d ≤ h*h) (gain : h*d' ≤ d*d) :
    factor h (j+1)*d' ≤ h*h := by
  have hs : h*factor h (j+1) ≤ factor h j*factor h j :=
    Nat.mul_div_le _ _
  apply le_of_mul_le_mul_left _ (Nat.mul_pos pos pos)
  calc
    h*h*(factor h (j+1)*d') = h*factor h (j+1)*(h*d') := by ring
    _ ≤ factor h j*factor h j*(d*d) := Nat.mul_le_mul hs gain
    _ = factor h j*d*(factor h j*d) := by ring
    _ ≤ h*h*(h*h) := Nat.mul_le_mul before before

theorem factor_lower (pos : 0 < h) (j : ℕ) : h+2^j ≤ factor h j := by
  induction j with
  | zero => simp [factor]
  | succ j ih =>
    rw [factor,Nat.le_div_iff_mul_le pos,pow_succ]
    apply le_trans _ (Nat.mul_le_mul ih ih)
    nlinarith [Nat.zero_le (2^j * 2^j)]

theorem factor_square {s : ℕ} (pos : 0 < h) (bound : s*h ≤ factor h j) :
    s*s*h ≤ factor h (j+1) := by
  rw [factor,Nat.le_div_iff_mul_le pos]
  exact le_trans (by apply le_of_eq; ring) (Nat.mul_le_mul bound bound)

theorem full_after_turns (pos : 0 < h) (small : 2*h ≤ 3*c)
    (bound : factor h (turns c)*d ≤ h*h) : d = 0 := by
  unfold turns at bound
  split at bound
  · have start : 2*h ≤ factor h 11 := by
      have := factor_lower pos 11
      omega
    have top := factor_square pos (factor_square pos (factor_square pos (factor_square pos start)))
    change 65536*h ≤ factor h 15 at top
    by_contra! hd
    have := Nat.mul_le_mul top (show 1 ≤ d by omega)
    nlinarith [Nat.mul_le_mul_right h (show h ≤ 1500 by omega)]
  · exact deficiency_zero (by omega) small ((Nat.mul_le_mul_right d (factor_lower pos _)).trans bound)

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} {p : G →+ ZMod q}
  {A E S : Finset G} {f : G → G × ℤ} {L : ℕ}

theorem many_unused (box : Rectangle p A E f h L) (size : S.card ≤ 2*turns A.card+2) :
    L*h < 2*(E \ S).card := by
  have hl := le_card_sdiff S E
  have := box.large
  have := box.dense
  have := box.short
  rw [mul_assoc] at this
  unfold turns at size
  split at size <;> omega

theorem unused_row (box : Rectangle p A E f h L) (size : S.card ≤ 2*turns A.card+2) :
    ∃ D ⊆ E \ S, h < 2*D.card ∧ ∃ w : ℤ, ∀ i ∈ D, (f i).2 = w := by
  have ht := many_unused box size
  have hl : L*(h/2) < (E \ S).card := by
    nlinarith [Nat.mul_le_mul_left L (show 2*(h/2) ≤ h by omega)]
  obtain ⟨w,_,_,big⟩ := crowded box.toStrip sdiff_subset hl
  exact ⟨_,filter_subset (fun i => (f i).2 = w) _,by omega,w,fun _ hi => (mem_filter.mp hi).2⟩

#print axioms factor_step
#print axioms factor_lower
#print axioms factor_square
#print axioms full_after_turns
#print axioms power_margin
#print axioms deficiency_zero
#print axioms many_unused
#print axioms unused_row

end Arxiv.«2612.03591».Threshold
