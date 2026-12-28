/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import GrowWidth

/-!
# Logarithmically many costly pairs suffice for a short strip
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z : ℕ} {l u v t : ℤ}

def canExpand (h L n z k : ℕ) : Bool :=
  decide (1 ≤ z ∧ z ≤ L ∧ z ≤ 2^k ∧ (k = 0 ∨ 2^(k-1) < z) ∧
    (z ≤ 1 ∨ z ≤ 2 ∧ L*h < 2*n ∨ L*h+2*(z-1) < 2*n) ∧
    (L ≤ z ∨ z = 1 ∧ 2 ≤ h ∧ (L-1)*h < n ∨ (L-z)*h+z < n))

set_option maxHeartbeats 1200000

theorem spread_width (box : Strip p A E f h L)
    (dense : z ≤ 1 ∨ z ≤ 2 ∧ L*h < 2*n ∨ L*h+2*(z-1) < 2*n)
    (top : z ≤ L) (room : L ≤ z ∨ z = 1 ∧ 2 ≤ h ∧ (L-1)*h < n ∨ (L-z)*h+z < n)
    (left : X ⊆ E) (ways : FreeShift p A X f l u)
    (spend : n ≤ X.card+w) (initial : w = 1 → n ≤ X.card)
    (pos : 1 ≤ w) (width : (w : ℤ) ≤ u-l+1)
    (reach : z ≤ 2^k*w) (le : l+k*(L : ℤ)-(2^k-1)*w ≤ B)
    (early : k = 0 ∨ 2^(k-1)*w < z)
    (fuel : z ≤ w+j) :
    Covers p A f B (weight A f-B) := by
  induction j generalizing X w k l u with
  | zero =>
    have : k = 0 := by
      rcases early with e|e
      · exact e
      have : 1 ≤ 2^(k-1) := Nat.one_le_pow _ _ (by decide)
      nlinarith
    subst k
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,sub_self,sub_zero] at le
    exact free_finish box left ways width le (keep_room box.pos (by omega) spend initial room)
  | succ j ih =>
    by_cases finished : k = 0
    · subst k
      simp only [pow_zero,one_mul] at reach
      simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,sub_self,sub_zero] at le
      exact free_finish box left ways width le (keep_room box.pos reach spend initial room)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero finished
    have early' : 2^k*w < z := by simpa using early
    have smaller : w < z := by
      have : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have many : L*h < 2*X.card := by
      by_cases init : w = 1
      · have := initial init
        omega
      omega
    rcases at_width box left many w with ⟨i,hi,small⟩ | ⟨i,hi,a,ha,eq⟩
    · obtain ⟨D,sub,ct,v,step,wide⟩ := raise_single box left ways width hi small
      by_cases same : 2^k*(w+1) < z
      · refine ih (w := w+1) (k := k.succ) sub step (by omega) (by omega)
          (by omega) wide (reach.trans (Nat.mul_le_mul_left _ (by omega))) ?_ (Or.inr same) (by omega)
        have : 1 ≤ (2:ℤ)^k.succ := one_le_pow₀ (by norm_num)
        rw [Nat.cast_succ w]
        nlinarith only [this,le]
      have shrink : k = 0 ∨ 2^(k-1)*(w+1) < z := by
        cases k with
        | zero => exact Or.inl rfl
        | succ k =>
          right
          rw [pow_succ] at early'
          simp only [Nat.succ_sub_one]
          nlinarith
      refine ih (w := w+1) (k := k) sub step (by omega) (by omega) (by omega)
        wide (le_of_not_gt same) ?_ shrink (by omega)
      have one : 1 ≤ (2:ℤ)^k := one_le_pow₀ (by norm_num)
      have sm : (2:ℤ)^k*w < z := by exact_mod_cast early'
      have zz : (z : ℤ) ≤ L := by exact_mod_cast top
      rw [Nat.cast_succ,pow_succ] at le
      rw [Nat.cast_succ]
      nlinarith only [one,sm,zz,le]
    obtain ⟨D,sub,ct,b,v,step,wide,fee⟩ := raise_pair box left ways width pos hi ha eq
    refine ih (w := 2*w) (k := k) sub step (by omega) (by omega) (by omega) wide
      (by rw [pow_succ,mul_assoc] at reach; exact reach) ?_ ?_ (by omega)
    · rw [Nat.cast_succ,pow_succ] at le
      push_cast
      nlinarith only [le,fee]
    · cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        right
        rw [pow_succ,mul_assoc] at early'
        exact early'

#print axioms spread_width

end Arxiv.«2612.03591».Threshold
