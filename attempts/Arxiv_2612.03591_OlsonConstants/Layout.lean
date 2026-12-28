/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LevelSeed
public import PairSeeds
public import Blocks
public import Columns

/-!
# Covering the interval with a cost valid under restoration
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E : Finset G} {f : G → G × ℤ} {h L j : ℕ}

theorem level_seed (box : Strip p A E f h L) (base : 119 ≤ A.card)
    (bound : 10*L*h < 13*A.card)
    (test : levelTest h L (bottom h L) (headCap h) j = true) :
    Covers p A f ((j+1 : ℤ)*L) (weight A f-(j+1 : ℤ)*L) := by
  have source := (starting_fibre box).2.2
  simp only [levelTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with t|⟨⟨t,u⟩,le⟩
  · exact low_seed box (strip_count box base bound) t (by omega)
  by_cases b : 10 ≤ A.card-E.card
  · have cov := low_seed box (strip_count box base bound) u (by omega)
    have c : ((rounds h 13 (h-11)+1 : ℤ)*L) ≤ (j+1 : ℤ)*L :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L)
    exact cov.restrict c (sub_le_sub_left c _)
  have lo := bottom_le base bound
  exact low_seed box (by omega) t (by omega)

theorem layout_cover (box : Strip p A E f h L) (base : 119 ≤ A.card)
    (bound : 10*L*h < 13*A.card) (upper : A.card < 500) :
    ∃ B, Works h A.card B ∧ Covers p A f B (weight A f-B) := by
  have short := bound
  rw [mul_assoc] at short
  have test := verified_layout box.pos box.levels (by omega)
  have lo := bottom_le base bound
  have low : 119 ≤ bottom h L := le_max_left _ _
  have n := strip_count box base bound
  have count := box.count
  have levels := box.levels
  simp only [layoutTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with (((bad|⟨two,charge⟩)|⟨pair,charge⟩)|⟨three,charge⟩)|⟨level,charge⟩
  · omega
  · exact ⟨_,charged low lo charge,by simpa using block_seed box n two⟩
  · refine ⟨_,charged low lo charge,?_⟩
    rw [Nat.cast_sub (by omega : 3 ≤ 5*L)]
    simpa using pair_seed box n pair
  · refine ⟨_,charged low lo charge,?_⟩
    rw [Nat.cast_sub (by omega : 6 ≤ 6*L)]
    simpa using three_seed box n three
  exact ⟨_,charged low lo charge,by simpa using level_seed box base bound level⟩

#print axioms level_seed
#print axioms layout_cover

end Arxiv.«2612.03591».Threshold
