/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Combined

/-!
# Using the support bounds inside the kernel and interpreting the height patterns
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

theorem combined_seed (box : Strip p A E f h L) (start : k ≤ A.card)
    (small : A.card ≤ 250) (test : combinedPack m h L k = true) :
    ∃ B : ℕ, repaid m h k B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [combinedPack,Bool.or_eq_true] at test
  rcases test with pack|nums
  · exact pack_seed box start pack
  obtain ⟨top,ground,upper⟩ := initial_estimates box
  have free : IsZeroSumFree (A \ E) := fun _ s => box.free _ (s.trans sdiff_subset)
  have est := Tariffs.proposed_prior G (A \ E)
    ((card_le_card (show A \ E ⊆ A from sdiff_subset)).trans_lt (by omega)) free
  rw [card_sdiff_of_subset box.part] at est
  have lower := max_le ground est
  have low : k-(A.card-E.card) ≤ E.card := by omega
  have count := box.count
  have pass := List.all_eq_true.mp nums (A.card-E.card) (List.mem_range.mpr (by omega))
  simp only [concretePack,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pass
  rcases pass with ((((bad | ⟨blocks,ok⟩) | ⟨ground,ok⟩) | ⟨_,next⟩) | rows) | patterns
  · omega
  · exact ⟨_,ok,by simpa using block_seed box low blocks⟩
  · exact ⟨_,ok,by simpa using low_seed box low ground lower⟩
  · obtain ⟨t,_,check⟩ := List.any_eq_true.mp next
    simp only [Bool.and_eq_true] at check
    exact ⟨_,check.2,climb_seed box low check.1 lower⟩
  · obtain ⟨arg,_,pass⟩ := List.any_eq_true.mp rows
    exact band_seed box low pass
  obtain ⟨arg,_,pass⟩ := List.any_eq_true.mp patterns
  exact series_seed box low pass

#print axioms combined_seed

end Arxiv.«2612.03591».Threshold
