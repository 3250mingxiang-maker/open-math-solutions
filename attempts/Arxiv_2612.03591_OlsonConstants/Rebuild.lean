/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import NextInterval

/-!
# Repeated interval extension with the parity bound
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def rebuild (m h a : ℕ) : List (ℕ × ℕ) → ℤ → Bool
  | [],B => reachFull m h a B
  | (s,k)::n,B =>
    let r := firstR m h a
    let J := loadSlack m h a B
    let t := (revisedHoles m h a r J s B+2*k-1)/h+1
    if s = 0 then tryDepth m h a r J k (rebuild m h a n)
    else expandTest m h a r J s k t B (rebuild m h a n)

def approved (m h a : ℕ) (plan : ℕ × List (ℕ × ℕ)) (B : ℕ) : Bool :=
  reachFull m h a B ||
    (decide (B ≤ plan.1) && rebuild m h a plan.2 plan.1)

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A : Finset G} {f : G → G × ℤ} {q : ℕ} {p : G →+ ZMod q}
  {m h a r R P j J u : ℕ} {n : List (ℕ × ℕ)} {B : ℤ}

theorem ready_finish [NeZero q]
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (half : 2*a ≤ Nat.card p.ker) (small : zeros A f ≤ a) (le : m ≤ A.card)
    (test : reachFull m (Nat.card p.ker) a B = true)
    (cover : Covers p A f B (weight A f-B)) : Saturated p A f := by
  obtain ⟨R,P,j,chart⟩ := make_chart ha align (rfl : Nat.card p.ker = Nat.card p.ker)
  have par := parity_upper onto ha crit align cap cover
  obtain ⟨eq,u,data⟩ := rows_at_load chart Nat.card_pos half small le
    (fun i hi => (align.2.1 i hi).1) par test
  exact finish_filled ha align cap eq data

theorem rebuild_finish [NeZero q]
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (half : 2*a ≤ Nat.card p.ker) (small : zeros A f ≤ a) (le : m ≤ A.card)
    (test : rebuild m (Nat.card p.ker) a n B = true)
    (cover : Covers p A f B (weight A f-B)) : Saturated p A f := by
  induction n generalizing B with
  | nil => exact ready_finish ha crit onto align cap half small le test cover
  | cons pair n ih =>
    rcases pair with ⟨s,k⟩
    rw [rebuild] at test
    obtain ⟨R,P,j,chart⟩ := make_chart ha align rfl
    have upper := upper_of_covered onto ha crit align cap cover
    have nn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (align.2.1 i hi).1
    have par := parity_upper onto ha crit align cap cover
    obtain ⟨_,fit⟩ := load_bound le small half Nat.card_pos par chart.cheap (chart_weight nn chart)
    have low := low_height le small Nat.card_pos chart.lower
    split at test
    · obtain ⟨_,next,cov⟩ := depth_next test Nat.card_pos low fit chart onto rfl ha align half small le
      exact ih next cov
    obtain ⟨_,next,cov⟩ := expand_next test low fit chart onto rfl ha align half small le upper cover
    exact ih next cov

theorem approved_finish [NeZero q] {v : ℕ} {plan : ℕ × List (ℕ × ℕ)}
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (half : 2*a ≤ Nat.card p.ker) (small : zeros A f ≤ a) (le : m ≤ A.card)
    (test : approved m (Nat.card p.ker) a plan v = true)
    (cover : Covers p A f v (weight A f-v)) : Saturated p A f := by
  simp only [approved,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with done' | ⟨le',path⟩
  · exact ready_finish ha crit onto align cap half small le done' cover
  exact rebuild_finish ha crit onto align cap half small le path
    (cover.restrict (by omega) (by omega))

#print axioms ready_finish
#print axioms rebuild_finish
#print axioms approved_finish

end Arxiv.«2612.03591».Threshold
