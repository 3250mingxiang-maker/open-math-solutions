/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Strip
public import Attained

/-!
# Starting with the kernel terms at height zero
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E : Finset G} {f : G → G × ℤ} {h L : ℕ}

theorem outside_height (box : Strip p A E f h L) (i : G) (hi : i ∈ A \ E) : (f i).2 = 0 := by
  obtain ⟨ha,he⟩ := mem_sdiff.mp hi
  have low := box.nn i ha
  rw [box.exterior_eq] at he
  exact le_antisymm (le_of_not_gt fun h => he (mem_filter.mpr ⟨ha,h⟩)) low

theorem starting_fibre (box : Strip p A E f h L) :
    Attained p (A \ E) f 0 (sums (A \ E) id) ∧
    weight (A \ E) f = 0 ∧ A.card-E.card+1 ≤ (sums (A \ E) id).card := by
  have hp (i : G) (hi : i ∈ A \ E) : p i = 0 := by
    have h := (mem_sdiff.mp hi).1
    have eq := outside_height box i hi
    have v := box.diagram i h
    rwa [box.kernel_id i h eq,eq,Int.cast_zero] at v
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨S,ss,rfl⟩ := mem_sums.mp hx
    refine ⟨?_,card_pos.mpr ⟨S,mem_reps.mpr ⟨ss,?_⟩⟩⟩
    · rw [map_sum,Int.cast_zero]
      exact sum_eq_zero (fun i hi => hp i (ss hi))
    · apply Prod.ext
      · rw [Prod.fst_sum]
        exact sum_congr rfl fun i hi =>
          box.kernel_id i (mem_sdiff.mp (ss hi)).1 (outside_height box i (ss hi))
      · rw [Prod.snd_sum]
        exact sum_eq_zero fun i hi => outside_height box i (ss hi)
  · rw [weight,Prod.snd_sum]
    exact sum_eq_zero (outside_height box)
  · rw [← card_sdiff_of_subset box.part]
    exact linear_support (fun _ h => box.free _ (h.trans sdiff_subset))

#print axioms outside_height
#print axioms starting_fibre

end Arxiv.«2612.03591».Threshold
