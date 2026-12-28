/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RegularTests

/-!
# Obtaining an interval that passes the supplied numerical test
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

variable {accept : ℕ → Bool}

theorem try_series_sound {mode low : ℕ} {steps : List ℕ}
    (box : Strip p A E f h L) (le : n ≤ E.card)
    (pass : trySeries accept h L n mode low steps = true) :
    ∃ B : ℕ, accept B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [trySeries,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨_,_,avail,fit,cost⟩,test⟩,value⟩ := pass
  obtain ⟨R,sub,size,rangeR⟩ := strip_band box (avail.trans le)
  have hd : n-R.card ≤ (E \ R).card := by rw [card_sdiff_of_subset sub]; omega
  rw [size] at hd
  obtain ⟨S,ss,a,b,seed,width,lo,up⟩ := pattern_sound box sdiff_subset hd test
  have room := allow_weight box le cost
  have wt := (weight_of_range R f low _ rangeR).1
  rw [size,← Nat.cast_mul] at wt
  exact ⟨_,value,seed_reserved box.diagram (ss.trans (sdiff_subset.trans box.part)) box.nn seed
    (sub.trans box.part) (Disjoint.mono_left ss sdiff_disjoint)
    (fun j hj => by have := (rangeR j hj).2; omega) (by omega) box.hi (by omega) lo⟩

theorem available_seed (box : Strip p A E f h L) (low : n ≤ E.card)
    (lower : g ≤ (sums (A \ E) id).card) (upper : (sums (A \ E) id).card ≤ h)
    (pass : available accept h L n g = true) :
    ∃ B : ℕ, accept B = true ∧ Covers p A f B (weight A f-B) := by
  have count := box.count
  simp only [available,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pass
  rcases pass with (((bad | ⟨blocks,ok⟩) | ⟨ground,ok⟩) | ⟨_,next⟩) | patterns
  · omega
  · exact ⟨_,ok,by simpa using block_seed box low blocks⟩
  · exact ⟨_,ok,by simpa using low_seed box low ground lower⟩
  · obtain ⟨t,_,check⟩ := List.any_eq_true.mp next
    simp only [Bool.and_eq_true] at check
    exact ⟨_,check.2,climb_seed box low check.1 lower⟩
  obtain ⟨arg,_,pass⟩ := List.any_eq_true.mp patterns
  exact try_series_sound box low pass

theorem pack_at (box : Strip p A E f h L) (start : k ≤ A.card)
    (small : A.card ≤ 250) (test : packAt accept h L k = true) :
    ∃ B : ℕ, accept B = true ∧ Covers p A f B (weight A f-B) := by
  obtain ⟨top,ground,upper⟩ := initial_estimates box
  have free : IsZeroSumFree (A \ E) := fun _ s => box.free _ (s.trans sdiff_subset)
  simp only [packAt,Bool.or_eq_true] at test
  rcases test with quick|nums
  · exact available_seed box (by omega) (by have := linear_support free; omega) upper quick
  have est := Tariffs.proposed_prior G (A \ E)
    ((card_le_card (show A \ E ⊆ A from sdiff_subset)).trans_lt (by omega)) free
  rw [card_sdiff_of_subset box.part] at est
  have pass := List.all_eq_true.mp nums (A.card-E.card) (List.mem_range.mpr (by omega))
  exact available_seed box (by omega) (max_le ground est) upper pass

#print axioms try_series_sound
#print axioms available_seed
#print axioms pack_at

end Arxiv.«2612.03591».Threshold
