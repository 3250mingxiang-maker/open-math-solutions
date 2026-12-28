/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Partial

/-!
A cyclic lower construction at the exceptional orders, and the precise finite
and large-order reductions. The analytic upper estimate is a hypothesis in
these reductions.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Finset

private theorem five_weights (s : ℕ) :
    2 * (∑ i ∈ range (5*s), (i/5+1)) = 5*s*(s+1) ∧
    (∑ i ∈ range (5*s), i%5) = 10*s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 5*(s+1) = 5*s+1+1+1+1+1 by omega]
    simp only [sum_range_succ]
    constructor
    · rw [show (5*s+1+1+1+1+1)*(s+1+1) = 5*s*(s+1) + 10*(s+1) by ring]
      omega
    · omega

/-- Five lifts of each positive height, and two elements in the kernel.
This includes every positive s, without any asymptotic or parity condition. -/
theorem cyclic_five_lower {s : ℕ} (hs : 1 ≤ s) :
    5*s+2 < olsonConstant (ZMod (5 * (∑ i ∈ range (5*s), (i/5+1)))) := by
  let m := ∑ i ∈ range (5*s), (i/5+1)
  change 5*s+2 < olsonConstant (ZMod (5*m))
  have hms : 2*m = 5*s*(s+1) := (five_weights s).1
  have hm : s < m := by nlinarith [Nat.mul_le_mul_left s hs]
  have hm0 : 0 < m := by omega
  let : NeZero (5*m) := ⟨by omega⟩
  let I := range (5*s+2)
  let w := fun i : ℕ => if i < 5*s then i/5+1 else 0
  let t := fun i : ℕ => if i < 5*s then i%5 else i+1-5*s
  let f := fun i : ℕ => w i + m * t i
  have hw (i : ℕ) (hi : i < 5*s+2) : w i < m := by
    unfold w
    split <;> omega
  have hmod (i : ℕ) (hi : i < 5*s+2) : f i % m = w i := by
    rw [show f i = w i + m * t i from rfl, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hw i hi)]
  have hw0 : ∑ i ∈ I, w i = m := by
    unfold I
    rw [sum_range_succ, sum_range_succ]
    have he : (∑ i ∈ range (5*s), w i) = m := by
      exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    simp [he, w]
  have ht0 : ∑ i ∈ range (5*s), t i = 10*s := by
    rw [← (five_weights s).2]
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have ht1 : ∑ i ∈ I, t i = 10*s+3 := by
    unfold I
    rw [sum_range_succ, sum_range_succ, ht0]
    have he : t (5*s) = 1 := by unfold t; split <;> omega
    have hf : t (5*s+1) = 2 := by unfold t; split <;> omega
    omega
  apply indexed_lower f
  · intro i hi
    have ht : t i ≤ 4 := by unfold t; split <;> omega
    have := Nat.mul_le_mul_left m ht
    have := hw i hi
    unfold f
    omega
  · intro i hi j hj h
    have hw' := (hmod i hi).symm.trans ((congrArg (· % m) h).trans (hmod j hj))
    unfold f at h
    rw [hw'] at h
    have ht' := Nat.eq_of_mul_eq_mul_left hm0 (Nat.add_left_cancel h)
    unfold w at hw'
    unfold t at ht'
    split_ifs at hw' ht' <;> omega
  intro J hJ hne hd
  change J ⊆ I at hJ
  unfold f at hd
  rw [sum_add_distrib, ← mul_sum] at hd
  have hdiv : m ∣ ∑ i ∈ J, w i := by
    apply (Nat.dvd_add_left (dvd_mul_right m (∑ i ∈ J, t i))).mp
    exact dvd_trans (dvd_mul_left m 5) hd
  have hle := sum_le_sum_of_subset (f := w) hJ
  rw [hw0] at hle
  by_cases hzero : (∑ i ∈ J, w i) = 0
  · have hsmall : J ⊆ {5*s,5*s+1} := by
      intro i hi
      have h0 := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
      rw [hzero] at h0
      have h1 := mem_range.mp (hJ hi)
      simp only [mem_insert, mem_singleton]
      unfold w at h0
      split at h0 <;> omega
    have hu := sum_le_sum_of_subset (f := t) hsmall
    rw [sum_pair (by omega : 5*s ≠ 5*s+1)] at hu
    have h1 : t (5*s) = 1 := by unfold t; split <;> omega
    have h2 : t (5*s+1) = 2 := by unfold t; split <;> omega
    have htpos : 0 < ∑ i ∈ J, t i := by
      apply sum_pos _ hne
      intro i hi
      have hi' := hsmall hi
      simp only [mem_insert, mem_singleton] at hi'
      rcases hi' with rfl | rfl <;> omega
    rw [hzero, zero_add, Nat.mul_comm 5 m] at hd
    have ht := Nat.dvd_of_mul_dvd_mul_left hm0 hd
    have := Nat.le_of_dvd htpos ht
    omega
  · have he : (∑ i ∈ J, w i) = m := le_antisymm hle (Nat.le_of_dvd (by omega) hdiv)
    have hbody : range (5*s) ⊆ J := by
      intro i hi
      by_contra hmiss
      have hin : insert i J ⊆ I := by
        apply insert_subset (mem_range.mpr (by have := mem_range.mp hi; omega)) hJ
      have hh := sum_le_sum_of_subset (f := w) hin
      rw [sum_insert hmiss, he, hw0, show w i = i/5+1 from ite_eq_left (mem_range.mp hi)] at hh
      omega
    have hlo := sum_le_sum_of_subset (f := t) hbody
    have hhi := sum_le_sum_of_subset (f := t) hJ
    rw [ht0] at hlo
    rw [ht1] at hhi
    rw [he, Nat.mul_comm 5 m, show m + m * (∑ i ∈ J, t i) = m * (1 + ∑ i ∈ J, t i) by ring] at hd
    have ht := Nat.dvd_of_mul_dvd_mul_left hm0 hd
    omega


/-- The cyclic lower bound at the exceptional orders, written without a quotient. -/
theorem cyclic_exceptional_lower {n s : ℕ} (hs : 1 ≤ s)
    (hn : 2*n = 25*s*(s+1)) : 5*s+2 < olsonConstant (ZMod n) := by
  have ht := (five_weights s).1
  have he : n = 5 * (∑ i ∈ range (5*s), (i/5+1)) := by nlinarith
  rw [he]
  exact cyclic_five_lower hs

/-- Sizes covered by the even, shifted-interval and five-lift constructions. -/
def CoveredSize (n k : ℕ) : Prop :=
  (Even n ∧ k*k < 2*n) ∨ k*(k+1) < 2*(n+2) ∨
    ∃ s : ℕ, 1 ≤ s ∧ k = 5*s+2 ∧ 2*n = 25*s*(s+1)

/-- A single numerical predicate is sufficient for *both* comparisons. -/
theorem covered_size_conclusions {n k : ℕ} (hn : 7 ≤ n) (h : CoveredSize n k) :
    k*k < 2*n ∧ k < olsonConstant (ZMod n) := by
  let : NeZero n := ⟨by omega⟩
  rcases h with ⟨he,hk⟩ | hk | ⟨s,hs,rfl,ho⟩
  · refine ⟨hk, ?_⟩
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
    subst n
    exact cyclic_even_lower hk
  · refine ⟨?_, cyclic_shifted_lower hn hk⟩
    by_cases hsmall : k ≤ 3
    · have := Nat.mul_le_mul hsmall hsmall
      omega
    · nlinarith
  · refine ⟨?_, cyclic_exceptional_lower hs ho⟩
    nlinarith

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem both_of_covered_sizes (hn : 7 ≤ Fintype.card G)
    (h : ∀ A : Finset G, IsZeroSumFree A → CoveredSize (Fintype.card G) A.card) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  constructor
  · intro A ht hf
    have hr := (Real.sqrt_le_iff.mp ht).2
    rw [sq] at hr
    have hnat : 2 * Fintype.card G ≤ A.card*A.card := by exact_mod_cast hr
    exact (covered_size_conclusions hn (h A hf)).1.not_ge hnat
  · refine Nat.sInf_le fun A hsize hf => ?_
    exact (covered_size_conclusions hn (h A hf)).2.ne hsize

/-- If a bound starts at set size m, this gives an explicit group-order cutoff. -/
theorem both_of_large_sets {m : ℕ} (hn : 7 ≤ Fintype.card G)
    (ht : m*m ≤ 2 * Fintype.card G)
    (h : ∀ A : Finset G, m ≤ A.card → IsZeroSumFree A →
      CoveredSize (Fintype.card G) A.card) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  apply both_of_covered_sizes hn
  intro A hf
  by_cases hA : m ≤ A.card
  · exact h A hA hf
  · right
    left
    have hsmall := Nat.mul_le_mul (show A.card ≤ m by omega) (show A.card+1 ≤ m by omega)
    omega

/-- The numerical implication used with the paper argument in effective.md.
The hypothesis about large free sets is explicit and is not proved by this theorem. -/
theorem both_of_large_profile (hn : 4558 ≤ Fintype.card G)
    (h : ∀ A : Finset G, 96 ≤ A.card → IsZeroSumFree A →
      CoveredSize (Fintype.card G) A.card) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) :=
  by
    apply both_of_covered_sizes (by omega)
    intro A hf
    by_cases hA : 96 ≤ A.card
    · exact h A hA hf
    have hc : A.card ≤ 95 := by omega
    by_cases he : Fintype.card G = 4558
    · left
      rw [he]
      exact ⟨⟨2279,rfl⟩, by nlinarith⟩
    · right
      left
      have : 4559 ≤ Fintype.card G := by omega
      nlinarith

/-- One excluded size suffices if the immediately preceding size is covered. -/
theorem both_of_search_exclusion (hn : 7 ≤ Fintype.card G) {k : ℕ}
    (hc : CoveredSize (Fintype.card G) k)
    (hexcl : ∀ A : Finset G, A.card = k+1 → ¬ IsZeroSumFree A) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  obtain ⟨hk,hz⟩ := covered_size_conclusions hn hc
  have hle : olsonConstant G ≤ k+1 := Nat.sInf_le hexcl
  refine ⟨?_, hle.trans hz⟩
  intro A ht hf
  have hs : A.card ≤ k := by
    have := lt_olsonConstant_of_isZeroSumFree hf
    omega
  have hr := (Real.sqrt_le_iff.mp ht).2
  rw [sq] at hr
  have hnat : 2 * Fintype.card G ≤ A.card*A.card := by exact_mod_cast hr
  exact hk.not_ge (hnat.trans (Nat.mul_le_mul hs hs))

#print axioms five_weights
#print axioms cyclic_five_lower
#print axioms cyclic_exceptional_lower
#print axioms covered_size_conclusions
#print axioms both_of_covered_sizes
#print axioms both_of_large_sets
#print axioms both_of_large_profile
#print axioms both_of_search_exclusion

end Arxiv.«2612.03591».Bounds
