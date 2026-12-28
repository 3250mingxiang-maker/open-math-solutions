/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ChooseBand
public import GroundChoice
public import Blocks
public import CheckingPacks

/-!
# Interpreting the numerical tests as covers in the group
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E : Finset G} {f : G → G × ℤ}
  {m h L k : ℕ}

theorem pack_seed (box : Strip p A E f h L) (start : k ≤ A.card)
    (test : packTest m h L k = true) :
    ∃ B : ℕ, repaid m h k B = true ∧ Covers p A f B (weight A f-B) := by
  have top := (initial_estimates box).1
  have low : k-betterCap h ≤ E.card := by omega
  have count := box.count
  simp only [packTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with ((bad | ⟨blocks,ok⟩) | ⟨ground,ok⟩) | rows
  · omega
  · exact ⟨_,ok,by simpa using block_seed box low blocks⟩
  · exact ⟨_,ok,by simpa using ground_seed box start ground⟩
  obtain ⟨arg,_,pass⟩ := List.any_eq_true.mp rows
  exact band_seed box low pass

theorem packs (box : Strip p A E f h L) (early : 80 ≤ A.card) (late : A.card < 300)
    (short : 10*L*h < 13*A.card) :
    ∃ k B : ℕ, 80 ≤ k ∧ k ≤ A.card ∧ repaid 141 h k B = true ∧
      Covers p A f B (weight A f-B) := by
  rw [mul_assoc] at short
  have le : baseSize h L ≤ A.card := by
    unfold baseSize
    rw [mul_assoc]
    omega
  obtain ⟨B,paid,cov⟩ := pack_seed box le (checked_pack box.pos box.levels (by omega))
  exact ⟨_,B,le_max_left _ _,le,paid,cov⟩

#print axioms pack_seed
#print axioms packs

end Arxiv.«2612.03591».Threshold
