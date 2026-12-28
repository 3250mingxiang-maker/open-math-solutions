/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LevelSeed
public import PackTests

/-!
# Checking each possible number of kernel terms for the shallow strips
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E : Finset G} {f : G → G × ℤ} {h L k j : ℕ}

theorem initial_estimates (box : Strip p A E f h L) :
    A.card-E.card ≤ betterCap h ∧
    groundLimit (A.card-E.card) ≤ (sums (A \ E) id).card ∧
    (sums (A \ E) id).card ≤ h := by
  have free : IsZeroSumFree (A \ E) := fun _ s => box.free _ (s.trans sdiff_subset)
  have limit := attained_le (starting_fibre box).1
  rw [← box.size] at limit
  have bound := box.kernel
  rw [← card_sdiff_of_subset box.part] at bound ⊢
  exact ⟨better_kernel free bound limit,ground_limit free,limit⟩

theorem ground_seed (box : Strip p A E f h L) (size : k ≤ A.card)
    (test : testLevels h L k (betterCap h) j = true) :
    Covers p A f ((j+1 : ℤ)*L) (weight A f-(j+1 : ℤ)*L) := by
  obtain ⟨bound,large,limit⟩ := initial_estimates box
  have supply := (starting_fibre box).2.2
  simp only [testLevels,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with ⟨_,pass | all⟩
  · exact low_seed box (by omega) pass (by omega)
  have point := List.all_eq_true.mp all (A.card-E.card) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at point
  have count := box.count
  rcases point with bad|⟨le,pass⟩
  · omega
  have cov := low_seed box (by omega) pass large
  have step : ((rounds h 13 (h-groundLimit (A.card-E.card))+1 : ℤ)*L) ≤ (j+1 : ℤ)*L :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L)
  exact cov.restrict step (sub_le_sub_left step _)

#print axioms initial_estimates
#print axioms ground_seed

end Arxiv.«2612.03591».Threshold
