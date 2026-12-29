import Mathlib.Tactic

/-! Deterministic inequalities for the Round 6 matching argument.
The moment lemma uses normalized absolute Fourier coefficients (maximum 1).
The reachability lemma counts destinations of a given set of surviving arcs. -/

namespace Kourovka.«20.100».Flow

open Finset

/-- Tangent bound for the moment calculation, with no division by x. -/
theorem power_bound (n : ℕ) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    x ^ n * (((n : ℝ) + 1) * b - n * x) ≤ b ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih hb
    have h' : 0 ≤ ((n : ℝ) + 1) * x ^ n * (x - b) ^ 2 := by positivity
    push_cast
    rw [pow_succ b (n + 1), pow_succ x n]
    nlinarith only [h,h']

/-- A z satisfying the scalar certificate is a lower bound for the
weighted mean. The distinguished index i is one attaining the maximum. -/
theorem weighted_mean {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u : ι → ℝ) (hu : ∀ i ∈ S, 0 ≤ u i)
    {i : ι} (hi : i ∈ S) (h1 : u i = 1)
    (n : ℕ) (hn : 0 < n) (z b : ℝ) (hb : 0 ≤ b)
    (hz : (n : ℝ) * z = (n + 1 : ℝ) * b)
    (cert : b ^ (n + 1) * (∑ j ∈ S.erase i, (u j)^2) ≤ n * (1-z)) :
    z * (∑ j ∈ S, (u j)^(n+2)) ≤ ∑ j ∈ S, (u j)^(n+3) := by
  have aux : ∀ j ∈ S.erase i, (n : ℝ) * (z * u j ^ (n+2) - u j ^ (n+3))
      ≤ b^(n+1) * (u j)^2 := by
    intro j hj
    have p := power_bound n (hu j (mem_of_mem_erase hj)) hb
    rw [← hz] at p
    convert mul_le_mul_of_nonneg_right p (sq_nonneg (u j)) using 1
    ring
  have h := sum_le_sum aux
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  rw [← add_sum_erase _ _ hi, ← add_sum_erase S (fun j => u j ^ (n + 3)) hi, h1,
      one_pow, one_pow]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by exact_mod_cast hn)
  linarith only [h,cert]

/-- Vertex occurrences when adjacent layers are paired as far as possible. -/
theorem layer_mass (r s k : ℝ) :
    k*(r+s) - (k-1)*min r s = k*max r s + min r s := by
  rcases le_total r s with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

/-- The imbalance can be charged to two absolute deviations plus the
two signed deviations. The signed terms combine with the edge counts. -/
theorem vertex_charge (a r s v : ℝ) (hv : 0 ≤ v) (ht : v ≤ 2) :
    max r s * v ≤ a*v + (r-a) + |r-a| + (s-a) + |s-a| := by
  have aux (x : ℝ) : (x-a)*v ≤ (x-a)+|x-a| := by
    rcases le_total x a with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
  rcases le_total r s with h | h
  · rw [max_eq_right h]; linarith only [aux s, neg_le_abs (r-a)]
  · rw [max_eq_left h]; linarith only [aux r, neg_le_abs (s-a)]

/-- The size estimate for the search allowing different colors at each source.
S is the set of reached vertices. E consists of all surviving arcs. -/
theorem destination_mass {V C : Type*} [DecidableEq V] [DecidableEq C]
    (S : Finset V) (F : Finset C) (E : Finset (V × V)) (col : V × V → C)
    (hs : ∀ e ∈ E, e.1 ∈ S) (hf : ∀ e ∈ E, col e ∈ F)
    (hc : ∀ e ∈ E, ∀ d ∈ E, e.2 = d.2 → col e = col d → e = d) :
    E.card ≤ (E.image Prod.snd).card * min S.card F.card := by
  calc
    E.card = ∑ b ∈ E.image Prod.snd, (E.filter (fun e => e.2 = b)).card :=
      card_eq_sum_card_image Prod.snd E
    _ ≤ ∑ _b ∈ E.image Prod.snd, min S.card F.card := by
      apply sum_le_sum
      intro b _
      apply le_min
      · apply card_le_card_of_injOn Prod.fst
        · intro e he
          exact hs e (mem_filter.mp he).1
        · intro e he d hd eq
          exact Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm)
      · apply card_le_card_of_injOn col
        · intro e he
          exact hf e (mem_filter.mp he).1
        · intro e he d hd eq
          exact hc e (mem_filter.mp he).1 d (mem_filter.mp hd).1
            ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) eq
    _ = _ := by simp

#print axioms power_bound
#print axioms weighted_mean
#print axioms layer_mass
#print axioms vertex_charge
#print axioms destination_mass

end Kourovka.«20.100».Flow
