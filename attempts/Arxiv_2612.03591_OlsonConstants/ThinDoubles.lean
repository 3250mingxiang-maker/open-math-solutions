/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import MixedWords

/-!
# When a small doubling constant forces three translates
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Growth Moment

open scoped Pointwise

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q] {P T : Finset Q}

theorem common_half (thin : 2*(T+T).card < 3*T.card)
    (sym : ∀ x ∈ T, -x ∈ T) {z : Q} (hz : z ∈ T+T) :
    T.card < 2*(T ∩ shift T z).card := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  have bound := card_le_card (union_subset (coset_inside (H := T) ha)
    (coset_inside (H := T) (sym b hb)))
  have eq := card_union_add_card_inter (shift T a) (shift T (-b))
  rw [shift_card,shift_card] at eq
  have sub : shift T a ∩ shift T (-b) ⊆ shift (T ∩ shift T (a+b)) (-b) := by
    intro u h
    obtain ⟨hu,ht⟩ := mem_inter.mp h
    exact mem_shift.mpr (mem_inter.mpr ⟨mem_shift.mp ht,mem_shift.mpr (by
      rw [show u - -b - (a+b) = u-a by abel]
      exact mem_shift.mp hu)⟩)
  have := card_le_card sub
  rw [shift_card] at this
  omega

theorem closed_double (thin : 2*(T+T).card < 3*T.card)
    (sym : ∀ x ∈ T, -x ∈ T) : Subclosed (T+T) := by
  intro x y hx hy
  have first := common_half thin sym hx
  have second := common_half thin sym hy
  have lim := card_le_card (union_subset (inter_subset_left (s₂ := shift T x) (s₁ := T))
    (inter_subset_left (s₂ := shift T y)))
  have eq := card_union_add_card_inter (T ∩ shift T x) (T ∩ shift T y)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T ∩ shift T x ∩ (T ∩ shift T y)).card by omega)
  obtain ⟨a,b⟩ := mem_inter.mp hz
  rw [show x-y = (z-y) + -(z-x) by abel]
  exact add_mem_add (mem_shift.mp (mem_inter.mp b).2)
    (sym _ (mem_shift.mp (mem_inter.mp a).2))

variable [Fintype Q]

theorem three_shifts (some : T.Nonempty) (sym : ∀ x ∈ T, -x ∈ T)
    (zero : 0 ∈ P) (neg : ∀ x ∈ P, -x ∈ P)
    (gen : AddSubgroup.closure (P : Set Q) = ⊤)
    (thin : 2*(T+T).card < 3*T.card)
    (small : 2*(T+T).card < Fintype.card Q) :
    3*T.card ≤ (P+T).card := by
  let H := T+T
  have hz : 0 ∈ H := by
    obtain ⟨t,ht⟩ := some
    exact mem_add.mpr ⟨_,ht,_,sym _ ht,add_neg_cancel _⟩
  have hs : Subclosed H := closed_double thin sym
  have out : ¬P ⊆ H := by
    intro sub
    have := congrArg Finset.card (closed_univ hz hs gen sub)
    rw [card_univ] at this
    unfold H at this
    omega
  obtain ⟨a,ha,ha'⟩ := not_subset.mp out
  have more : ¬P ⊆ H ∪ shift H a := by
    intro sub
    have ha'' : -a-a ∈ H := by
      rcases mem_union.mp (sub (neg a ha)) with hn|hn
      · exact False.elim (ha' (by simpa using hs hz hn))
      · exact mem_shift.mp hn
    have eq := closed_univ (mem_union_left _ hz) (two_cosets hz hs ha'') gen sub
    have t := card_union_le H (shift H a)
    rw [eq,card_univ,shift_card] at t
    unfold H at t
    omega
  obtain ⟨b,hb,hb'⟩ := not_subset.mp more
  have diff {x y : Q} (hx : x ∈ T) (hy : y ∈ T) : x-y ∈ H := by
    rw [sub_eq_add_neg]
    exact add_mem_add hx (sym y hy)
  have left : Disjoint T (shift T a) := by
    rw [disjoint_left]
    intro z ht h
    exact ha' (by simpa using diff ht (mem_shift.mp h))
  have right : Disjoint (T ∪ shift T a) (shift T b) := by
    rw [disjoint_left]
    intro z hz h
    apply hb'
    rw [mem_union,mem_shift]
    rcases mem_union.mp hz with ht|ht
    · exact .inl (by simpa using diff ht (mem_shift.mp h))
    · right
      rw [show b-a=z-a-(z-b) by abel]
      exact diff (mem_shift.mp ht) (mem_shift.mp h)
  have count := card_le_card (union_subset
    (union_subset (subset_add_left T zero) (coset_inside ha)) (coset_inside hb))
  rw [card_union_of_disjoint right,card_union_of_disjoint left,shift_card,shift_card,add_comm T P] at count
  omega

#print axioms common_half
#print axioms closed_double
#print axioms three_shifts

end Arxiv.«2612.03591».Lift
