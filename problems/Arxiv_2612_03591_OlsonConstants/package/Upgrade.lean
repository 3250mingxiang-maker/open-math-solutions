/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RefineEnd
public import HoleCount

/-!
# Using either the ordinary or the quadratic bound for a repair
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def revisedHoles (m h a r J s : ℕ) (B : ℤ) : ℕ :=
  min (J/(r-s)) (curveCost m h a s B)

def expandTest (m h a r J s k t : ℕ) (B : ℤ) (next : ℤ → Bool) : Bool :=
  let low : ℤ := k*(2*(t : ℤ)+1)
  decide (s < r ∧ s*h+a ≤ m ∧ 1 ≤ k ∧ 2*t ≤ s ∧ revisedHoles m h a r J s B+2*k ≤ t*h ∧
    B ≤ k*(2*(s : ℤ)+1-2*t)+1 ∧ low < B) && next low

/-- A zero first entry asks for a depth step. A positive first entry
asks for the corresponding number of levels for disjoint pairs. -/
def upgraded (m h a : ℕ) : List (ℕ × ℕ) → ℤ → Bool
  | [],B => finalTest m h a B
  | (s,k)::n,B =>
    let r := firstR m h a
    let J := slack m h a B
    let t := (revisedHoles m h a r J s B+2*k-1)/h+1
    if s = 0 then tryDepth m h a r J k (upgraded m h a n)
    else expandTest m h a r J s k t B (upgraded m h a n)

def cleared (m h a : ℕ) (plan : ℕ × List (ℕ × ℕ)) (B : ℕ) : Bool :=
  finalTest m h a B ||
    (decide (B ≤ plan.1) && upgraded m h a plan.2 plan.1)

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A : Finset G} {f : G → G × ℤ} {q : ℕ} {p : G →+ ZMod q}
  {m h a r R P j J u : ℕ} {n : List (ℕ × ℕ)} {B : ℤ}

theorem advance_depth (test : tryDepth m h a r J u (upgraded m h a n) = true)
    (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (cap : 2*a ≤ h) (bound : zeros A f ≤ a) (le : m ≤ A.card) :
    ∃ B, upgraded m h a n B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [tryDepth,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨early,inside⟩,test⟩ := test
  obtain ⟨lt,step⟩ := moved_depth inside low fit
  have dense := chart_dense chart lt step
  rcases test with ⟨pair,next⟩ | ⟨triple,next⟩
  · exact ⟨_,next,pair_tighten onto hk cap bound le ha align pair pos low fit chart dense⟩
  have thin : j/(R-1) ≤ J/(r-1) :=
    (Nat.div_le_div_right fit).trans (Nat.div_le_div_left (by omega) (by omega))
  have sparse := chart_dense chart (show 1 < R by omega) thin
  exact ⟨_,next,triple_tighten triple pos low fit chart sparse dense onto hk ha align bound le⟩

theorem expanded {s k t : ℕ} (test : expandTest m h a r J s k t B (upgraded m h a n) = true)
    (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (half : 2*a ≤ h) (small : zeros A f ≤ a) (large : m ≤ A.card)
    (upper : Upper A.card h (zeros A f) (weight A f) B)
    (cover : Covers p A f B (weight A f-B)) :
    ∃ B, upgraded m h a n B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [expandTest,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨early,below,pos,up,plenty,overlap,_⟩,next⟩ := test
  have nn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (align.2.1 i hi).1
  have cost : Upper A.card h (zeros A f) (P+j : ℕ) B := by
    rw [Nat.cast_add,← chart_weight nn chart]
    exact upper
  have thin : j/(R-s) ≤ J/(r-s) :=
    (Nat.div_le_div_right fit).trans (Nat.div_le_div_left (by omega) (by omega))
  have small₁ := chart_dense chart (show s < R by omega) thin
  have small₂ := curve_count (hk.symm ▸ Nat.card_pos) chart cost (exterior_count nn)
    half small large below
  have dense : Dense A f h s (revisedHoles m h a r J s B) := by
    unfold Dense at *
    unfold revisedHoles
    omega
  obtain ⟨hp,_,_,I,hr,eq⟩ := align
  have inj : Set.InjOn f A := by
    intro i hi j hj e
    apply injective_signs ha I hi hj
    rw [← eq]
    exact congrArg Prod.fst e
  have new := several_pairs chart dense hk onto hp inj Subset.rfl pos
    (t := t) (by omega) rfl rfl (by omega)
  exact ⟨_,next,mend hp cover new overlap⟩

theorem upgrade_finish [NeZero q] (large : 96 ≤ A.card)
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (half : 2*a ≤ Nat.card p.ker) (small : zeros A f ≤ a) (le : m ≤ A.card)
    (test : upgraded m (Nat.card p.ker) a n B = true)
    (cover : Covers p A f B (weight A f-B)) : Saturated p A f := by
  induction n generalizing B with
  | nil => exact endpoint_finish (n := 0) large ha crit onto align cap half small le test cover
  | cons pair n ih =>
    rcases pair with ⟨s,k⟩
    rw [upgraded] at test
    obtain ⟨R,P,j,chart⟩ := make_chart ha align rfl
    have upper := upper_of_covered onto ha crit align cap cover
    have nn : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (align.2.1 i hi).1
    obtain ⟨_,fit⟩ := slack_bound le small half Nat.card_pos upper chart.cheap (chart_weight nn chart)
    have low := low_height le small Nat.card_pos chart.lower
    split at test
    · obtain ⟨_,next,cov⟩ := advance_depth test Nat.card_pos low fit chart onto rfl ha align half small le
      exact ih next cov
    obtain ⟨_,next,cov⟩ := expanded test low fit chart onto rfl ha align half small le upper cover
    exact ih next cov

theorem clear_finish [NeZero q] {v : ℕ} {plan : ℕ × List (ℕ × ℕ)} (large : 96 ≤ A.card)
    (ha : IsZeroSumFree A) (crit : Critical A) (onto : Function.Surjective p)
    (align : Oriented A p f) (cap : KernelBounds (Nat.card p.ker) (zeros A f))
    (half : 2*a ≤ Nat.card p.ker) (small : zeros A f ≤ a) (le : m ≤ A.card)
    (test : cleared m (Nat.card p.ker) a plan v = true)
    (cover : Covers p A f v (weight A f-v)) : Saturated p A f := by
  simp only [cleared,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with done' | ⟨le',path⟩
  · exact endpoint_finish (n := 0) large ha crit onto align cap half small le done' cover
  exact upgrade_finish large ha crit onto align cap half small le path
    (cover.restrict (by omega) (by omega))

#print axioms advance_depth
#print axioms expanded
#print axioms upgrade_finish
#print axioms clear_finish

end Arxiv.«2612.03591».Threshold
