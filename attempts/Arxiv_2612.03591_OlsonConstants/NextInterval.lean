/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LastRows

/-!
# Two sufficient conditions for a smaller endpoint
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A : Finset G} {f : G → G × ℤ} {q : ℕ} {p : G →+ ZMod q}
  {m h a r R P j J u : ℕ} {next : ℤ → Bool} {B : ℤ}

theorem depth_next (test : tryDepth m h a r J u next = true)
    (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (cap : 2*a ≤ h) (bound : zeros A f ≤ a) (le : m ≤ A.card) :
    ∃ B, next B = true ∧ Covers p A f B (weight A f-B) := by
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

theorem expand_next {s k t : ℕ} (test : expandTest m h a r J s k t B next = true)
    (low : r ≤ R) (fit : j ≤ J) (chart : Chart A f h R P j)
    (onto : Function.Surjective p) (hk : h = Nat.card p.ker)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (half : 2*a ≤ h) (small : zeros A f ≤ a) (large : m ≤ A.card)
    (upper : Upper A.card h (zeros A f) (weight A f) B)
    (cover : Covers p A f B (weight A f-B)) :
    ∃ B, next B = true ∧ Covers p A f B (weight A f-B) := by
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

#print axioms depth_next
#print axioms expand_next

end Arxiv.«2612.03591».Threshold
