/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BinaryCosets

/-!
# Bounding every directional boundary while retaining all involutions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support Moment

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A C I K X : Finset G} {i j m c b t d N : ℕ} {x : G}

theorem fixed_boundary (hx : x ∈ involutions C) : boundary (core C id) x ≤ 2 := by
  obtain ⟨_,eq⟩ := mem_filter.mp hx
  have sub : shift (core C id) x \ core C id ⊆ ({0,∑ i ∈ C, id i} : Finset G) := by
    intro y hy
    obtain ⟨hs,out⟩ := mem_sdiff.mp hy
    have base := (mem_sdiff.mp (mem_shift.mp hs)).1
    have inSum : x ∈ sums (involutions C) id := mem_sums.mpr
      ⟨{x},singleton_subset_iff.mpr hx,by simp⟩
    have whole := binary_period (show involutions C ⊆ C from filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2) base inSum
    rw [sub_sub,show x+x=0 by exact (congrArg (x+·) eq).trans (add_neg_cancel x),sub_zero] at whole
    exact of_not_not fun miss => out (mem_sdiff.mpr ⟨whole,miss⟩)
  exact (card_le_card sub).trans (by
    have := card_insert_le 0 ({∑ i ∈ C, id i} : Finset G)
    rw [card_singleton] at this
    exact this)

theorem remaining_fixed (hx : x ∈ C \ involutions C) :
    involutions C ⊆ C.erase x ∧ involutions (C.erase x) = involutions C := by
  have keep : involutions C ⊆ C.erase x := fun y hy =>
    mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hx).2 hy,(mem_filter.mp hy).1⟩
  refine ⟨keep,Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
  · obtain ⟨m,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_erase.mp m).2,e⟩
  exact mem_filter.mpr ⟨keep hy,(mem_filter.mp hy).2⟩

theorem movable_erasure (ha : IsZeroSumFree C) (hc : 2 ≤ C.card)
    (room : (involutions C).card < C.card) :
    ∃ g ∈ C, (involutions (C.erase g)).card = (involutions C).card ∧
      ∃ d : ℕ, d + (sums (C.erase g) id).card = (sums C id).card ∧
      ∀ x ∈ directions C, boundary (core C id) x ≤ d := by
  have pos : (C \ involutions C).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (show involutions C ⊆ C from filter_subset _ _)]
    omega
  obtain ⟨g,hg,least⟩ := exists_min_image _ (fun g => (sums (C.erase g) id).card) pos
  obtain ⟨keep,eq⟩ := remaining_fixed hg
  have mem := (mem_sdiff.mp hg).1
  have gain := protected_gain ha mem keep (fun _ h => (mem_filter.mp h).2)
  let d := (sums C id).card-(sums (C.erase g) id).card
  have bound (x : G) (hx : x ∈ C) : boundary (core C id) x ≤ d := by
    unfold d
    by_cases fixed : x ∈ involutions C
    · have low := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ (involutions C).card from card_pos.mpr ⟨x,fixed⟩)
      have := fixed_boundary fixed
      omega
    have := erase_step ha hc hx
    have small : (sums (C.erase g) id).card ≤ (sums (C.erase x) id).card :=
      least x (mem_sdiff.mpr ⟨hx,fixed⟩)
    omega
  have divpos : 0 < 2^(involutions C).card := pow_pos (by decide) _
  refine ⟨g,mem,congrArg card eq,d,Nat.sub_add_cancel (by omega),fun x hx => ?_⟩
  rcases mem_directions.mp hx with rfl|h|h
  · simp [boundary,shift]
  · exact bound x h
  rw [← boundary_neg]
  exact bound _ h

#print axioms fixed_boundary
#print axioms remaining_fixed
#print axioms movable_erasure

end Arxiv.«2612.03591».Growth
