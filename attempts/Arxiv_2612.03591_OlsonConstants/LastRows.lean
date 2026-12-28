/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ParityCost

/-!
# The first full rows from the exact excess weight
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Packing

variable {G : Type} [AddCommGroup G] {A : Finset G} {f : G → G × ℤ} {m h a r R P j J : ℕ} {B : ℤ}

def reachFull (m h a : ℕ) (B : ℤ) : Bool :=
  let r := firstR m h a
  let J := loadSlack m h a B
  let u := r-J-1
  decide (loadCost m h a B < 0 ∨
    (a = h/2 ∧ h ≤ 29 ∧ loadCost m h a B < 2*m ∧ J+5 ≤ r ∧
     2*(r+J+5) ≤ h*u*(u+1)))

theorem room_forward (pos : 0 < h) (low : r ≤ R) (width : J+5 ≤ r)
    (base : 2*(r+J+5) ≤ h*(r-J-1)*(r-J-1+1)) :
    2*(R+J+5) ≤ h*(R-J-1)*(R-J-1+1) := by
  induction R,low using Nat.le_induction with
  | base => exact base
  | succ R le ih =>
    rw [show R+1-J-1 = R-J-1+1 by omega]
    have := Nat.mul_le_mul (show 1 ≤ h from pos) (show 4 ≤ R-J-1 by omega)
    nlinarith only [this,ih]

theorem rows_at_load (chart : Chart A f h R P j) (pos : 0 < h)
    (cap : 2*a ≤ h) (small : zeros A f ≤ a)
    (le : m ≤ A.card) (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (hi : ParityUpper A.card h (weight A f) B) (test : reachFull m h a B = true) :
    h/2 = zeros A f ∧ ∃ u, FullRows A f h u := by
  obtain ⟨bound,fit⟩ := load_bound le small cap pos hi chart.cheap (chart_weight nn chart)
  have low := low_height le small pos chart.lower
  have base : 0 ≤ 2*(h : ℤ)*j := by positivity
  have nonneg : 0 ≤ 2*((a : ℤ)-zeros A f)*m :=
    mul_nonneg (mul_nonneg (by norm_num) (by omega)) (Int.natCast_nonneg m)
  simp only [reachFull,decide_eq_true_eq] at test
  rcases test with neg|⟨sat,top,cost,width,room⟩
  · omega
  have eq : a = zeros A f := by
    by_contra! bad
    have hi' := mul_le_mul_of_nonneg_right (show 1 ≤ (a : ℤ)-zeros A f by omega)
      (Int.natCast_nonneg m)
    linarith
  let J := loadSlack m h a B
  let u := R-J-1
  have thick := room_forward pos low width room
  have reach : J+5 ≤ R := width.trans low
  have full := chart_dense chart (show u < R by unfold u; omega)
    (show j/(R-u) ≤ 0 by rw [Nat.div_eq_of_lt (by unfold u J; omega)])
  refine ⟨by omega,u,pos,top,.inr ⟨by unfold u; omega,?_⟩,chart.cap,?_⟩
  · intro i hi
    have := chart_bound chart i hi
    exact le_trans (by omega) thick
  intro v hv
  have := chart_upto chart full hv
  have := initial_capacity chart.positive chart.cap v
  omega

#print axioms room_forward
#print axioms rows_at_load

end Arxiv.«2612.03591».Threshold
