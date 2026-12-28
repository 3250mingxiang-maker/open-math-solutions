/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import interior_strips

/-!
# Kourovka 20.12. Two six-element pieces need at least three common points
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

/-- Six or more points carried by at most three row cosets. -/
structure SliceBounds (u x a : G) (P : Finset G) : Prop where
  mem : a ∈ P
  size : 6 ≤ #P
  rows : #(sites (Subgroup.zpowers x) P) ≤ 3
  layers : 3 ≤ #(sites (Subgroup.zpowers u) P)
  off : #(sites (Subgroup.zpowers u) P) ≤ 3 → Beyond u x

theorem SliceBounds.half (p : SliceBounds u x a P) (q : SliceBounds u x b Q)
    (small : #(P ∩ Q) ≤ 2) :
    3 ≤ #(((P ∪ Q) \ ({a,b} ∪ (P ∩ Q))) ∩ P) := by
  let S := (P ∪ Q) \ ({a,b} ∪ (P ∩ Q))
  have sub : P ⊆ (S ∩ P) ∪ insert a (P ∩ Q) := by
    intro z hz
    by_cases e : z = a
    · exact mem_union_right _ (mem_insert.mpr (.inl e))
    by_cases r : z ∈ Q
    · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hz,r⟩))
    apply mem_union_left
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hz,?_⟩,hz⟩
    rintro h
    rcases mem_union.mp h with k|k
    · rcases mem_insert.mp k with f|f
      · exact e f
      exact r ((mem_singleton.mp f).symm ▸ q.mem)
    exact r (mem_inter.mp k).2
  have k := (p.size.trans (card_le_card sub)).trans (card_union_le _ _)
  have z := card_insert_le a (P ∩ Q)
  change 3 ≤ #(S ∩ P)
  omega

theorem SliceBounds.overlap (p : SliceBounds u x a P) (q : SliceBounds u x b Q)
    (h2 : HasUniqueNProd 2 G) (une : u ≠ 1)
    (step : ∀ t ∈ P ∪ Q, t ∉ {a,b} ∪ (P ∩ Q) →
      u⁻¹*t ∈ P ∪ Q ∧ u*t ∈ P ∪ Q) : 3 ≤ #(P ∩ Q) := by
  by_contra! lt
  let S := (P ∪ Q) \ ({a,b} ∪ (P ∩ Q))
  have hs : 3 ≤ #(S ∩ P) := p.half q (by omega)
  have ht : 3 ≤ #(S ∩ Q) := by
    have e := q.half p (by rw [inter_comm];omega)
    rw [union_comm Q P,pair_comm b a,inter_comm Q P] at e
    exact e
  have inc : P ∪ Q ⊆ S ∪ ({a,b} ∪ (P ∩ Q)) :=
    fun t h => by
      by_cases e : t ∈ {a,b} ∪ (P ∩ Q)
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨h,e⟩)
  have inner := interior_exceptions h2 une (Subgroup.mem_zpowers u)
    (sdiff_subset : S ⊆ P ∪ Q) (fun t h => step t (mem_sdiff.mp h).1 (mem_sdiff.mp h).2) inc
  have bound := inner.trans ((card_union_le _ _).trans (Nat.add_le_add_right card_le_two _))
  change #(sites (Subgroup.zpowers u) (P ∪ Q)) + #(sites (Subgroup.zpowers u) S) ≤
    2 + #(P ∩ Q) at bound
  have s : S.Nonempty := card_pos.mp (by
    have k := hs.trans (card_le_card inter_subset_left)
    omega)
  obtain ⟨z,hz⟩ := s
  have one := card_pos.mpr ⟨_,at_site (Subgroup.zpowers u) hz⟩
  have n := card_le_card (sites_mono (Subgroup.zpowers u) (subset_union_left : P ⊆ P ∪ Q))
  have m := p.layers
  have h := p.off (by omega)
  obtain ⟨t,e⟩ := h.slice_intersection (by omega) p.rows q.rows hs ht (card_pos.mp (by omega))
  exact (mem_sdiff.mp (mem_inter.mp e).1).2 (mem_union_right _ (mem_inter.mp e).2)

#print axioms SliceBounds.half
#print axioms SliceBounds.overlap

end Kourovka.«20.12»
