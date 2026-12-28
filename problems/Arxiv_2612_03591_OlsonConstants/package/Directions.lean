/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Cosets

/-!
# Growth of the signed directions of a free set

The only cardinality input about smaller subgroups is a bound on how
many of the given terms can lie inside one of order below the set size.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def directions (C : Finset G) : Finset G := insert 0 (C ∪ C.image (-·))

def involutions (C : Finset G) : Finset G := C.filter fun x => x = -x

variable {C H : Finset G}

theorem mem_directions {g : G} : g ∈ directions C ↔ g = 0 ∨ g ∈ C ∨ -g ∈ C := by
  rw [directions,mem_insert,mem_union,mem_image]
  constructor
  · rintro (hz|hc|⟨x,hx,rfl⟩)
    · exact .inl hz
    · exact .inr (.inl hc)
    · exact .inr (.inr (by simpa using hx))
  · rintro (hz|hc|hc)
    · exact .inl hz
    · exact .inr (.inl hc)
    · exact .inr (.inr ⟨_,hc,neg_neg _⟩)

theorem zero_direction (C : Finset G) : 0 ∈ directions C := mem_insert_self _ _

theorem symmetric_directions (g : G) (hg : g ∈ directions C) : -g ∈ directions C := by
  simp only [mem_directions,neg_neg,neg_eq_zero] at hg ⊢
  tauto

theorem pair_involution (ha : IsZeroSumFree C) {g : G} (hg : g ∈ C) (hi : -g ∈ C) :
    g = -g := by
  by_contra h
  have hs : ({g,-g} : Finset G) ⊆ C := insert_subset hg (singleton_subset_iff.mpr hi)
  exact ha _ hs (insert_nonempty _ _) (by simp [h])

theorem count_directions (ha : IsZeroSumFree C) :
    (directions C).card + (involutions C).card = 2*C.card+1 := by
  have h0 : (0 : G) ∉ C := fun h => not_isZeroSumFree_of_zero_mem h ha
  have h : 0 ∉ C ∪ C.image (-·) := by
    intro he
    rcases mem_union.mp he with he|he
    · exact h0 he
    obtain ⟨x,hx,he⟩ := mem_image.mp he
    exact h0 ((neg_eq_zero.mp he) ▸ hx)
  have inter : C ∩ C.image (-·) = involutions C := by
    ext x
    rw [mem_inter,mem_image,involutions,mem_filter]
    constructor
    · rintro ⟨hx,⟨y,hy,rfl⟩⟩
      exact ⟨hx,pair_involution ha hx (by simpa using hy)⟩
    · rintro ⟨hx,e⟩
      exact ⟨hx,x,hx,e.symm⟩
  have hcard := card_inter_add_card_union C (C.image (-·))
  rw [inter,card_image_of_injective _ neg_injective] at hcard
  rw [directions,card_insert_of_notMem h]
  omega

theorem within_subgroup (hz : 0 ∈ H) (hs : Subclosed H) :
    directions C ∩ H ⊆ directions (C ∩ H) := by
  intro x hx
  simp only [mem_inter,mem_directions] at hx ⊢
  rcases hx with ⟨hz'|hc|hc,hm⟩
  · exact .inl hz'
  · exact .inr (.inl ⟨hc,hm⟩)
  · exact .inr (.inr ⟨hc,by simpa using hs hz hm⟩)

theorem direction_closure (gen : AddSubgroup.closure (C : Set G) = ⊤) :
    AddSubgroup.closure (directions C : Set G) = ⊤ := by
  apply top_unique
  rw [← gen]
  exact AddSubgroup.closure_mono (fun _ hx => mem_directions.mpr (.inr (.inl hx)))

def width (C : Finset G) (i : ℕ) : ℕ := 2*C.card + 1 - min C.card i

def slope (x a : ℕ) : ℕ := max ((2*x+2)/3) (x-1-2*a)

theorem width_bound (ha : IsZeroSumFree C) {i : ℕ} (hi : (involutions C).card ≤ i) :
    width C i ≤ (directions C).card := by
  have hu : (involutions C).card ≤ C.card := card_le_card (filter_subset _ _)
  have := count_directions ha
  unfold width
  omega

theorem signed_balls [Fintype G] (ha : IsZeroSumFree C)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    {i a : ℕ} (hi : (involutions C).card ≤ i)
    (cap : ∀ H : Finset G, 0 ∈ H → Subclosed H → H.card < C.card → (C ∩ H).card ≤ a)
    (j : ℕ) :
    min (Fintype.card G) (width C i + j * slope (width C i) a) ≤
      ((j+1) • directions C).card := by
  have cut (H : Finset G) (hz : 0 ∈ H) (hs : Subclosed H) (hc : H.card < C.card) :
      (directions C ∩ H).card ≤ 1+2*a := by
    have hpart : IsZeroSumFree (C ∩ H) := fun _ h => ha _ (h.trans inter_subset_left)
    have := count_directions hpart
    have hl := cap H hz hs hc
    have he := card_le_card (within_subgroup (C := C) hz hs)
    omega
  have hw := width_bound ha hi
  apply ball_growth (zero_direction C) symmetric_directions (direction_closure gen) hw _ j
  exact speed_bound (zero_direction C) hw (Nat.sub_le _ _) le_rfl cut

#print axioms mem_directions
#print axioms zero_direction
#print axioms symmetric_directions
#print axioms pair_involution
#print axioms count_directions
#print axioms within_subgroup
#print axioms direction_closure
#print axioms width_bound
#print axioms signed_balls

end Arxiv.«2612.03591».Growth
