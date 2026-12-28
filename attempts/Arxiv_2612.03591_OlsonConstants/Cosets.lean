/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Atom

/-!
# Three cosets and uniform growth in a symmetric generating set

An atom containing zero gives a subgroup H. The translate H+D must
contain at least three cosets if it is proper. This gives the lower
bound on expansion used in the word count.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Subclosed (S : Finset G) : Prop := ∀ ⦃x y : G⦄, x ∈ S → y ∈ S → x-y ∈ S

variable {H D : Finset G}

omit [DecidableEq G] in
theorem add_closed (hz : 0 ∈ H) (hs : Subclosed H) {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : x+y ∈ H := by
  simpa using hs hx (hs hz hy)

def subgroup (H : Finset G) (hz : 0 ∈ H) (hs : Subclosed H) : AddSubgroup G where
  carrier := H
  zero_mem' := hz
  add_mem' := fun hx hy => add_closed hz hs hx hy
  neg_mem' := fun hx => by
    change -_ ∈ H
    simpa using hs hz hx

omit [DecidableEq G] in
theorem closed_univ [Fintype G] (hz : 0 ∈ H) (hs : Subclosed H)
    (hg : AddSubgroup.closure (D : Set G) = ⊤) (hd : D ⊆ H) : H = univ := by
  have he : AddSubgroup.closure (D : Set G) ≤ subgroup H hz hs :=
    (AddSubgroup.closure_le _).mpr hd
  rw [hg] at he
  exact eq_univ_iff_forall.mpr fun x => he (show x ∈ (⊤ : AddSubgroup G) from trivial)

theorem two_cosets (hz : 0 ∈ H) (hs : Subclosed H) {a : G} (ha : -a-a ∈ H) :
    Subclosed (H ∪ shift H a) := by
  intro x y hx hy
  simp only [mem_union,mem_shift] at hx hy ⊢
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact .inl (hs hx hy)
  · right
    rw [show x-y-a = x-(y-a)+(-a-a) by abel]
    exact add_closed hz hs (hs hx hy) ha
  · exact .inr (by rw [show x-y-a=x-a-y by abel]; exact hs hx hy)
  · exact .inl (by rw [show x-y=x-a-(y-a) by abel]; exact hs hx hy)

theorem coset_inside {a : G} (ha : a ∈ D) : shift H a ⊆ H+D := by
  intro x hx
  exact mem_add.mpr ⟨_,mem_shift.mp hx,_,ha,sub_add_cancel _ _⟩

theorem coset_apart (hs : Subclosed H) {a : G} (ha : a ∉ H) :
    Disjoint H (shift H a) := by
  rw [disjoint_left]
  intro x hx h
  exact ha (by simpa using hs hx (mem_shift.mp h))

variable [Fintype G]

theorem three_cosets (hz : 0 ∈ H) (hs : Subclosed H) (h0 : 0 ∈ D)
    (sym : ∀ d ∈ D, -d ∈ D) (hg : AddSubgroup.closure (D : Set G) = ⊤)
    (hp : (H+D).card < Fintype.card G) : 3*H.card ≤ (H+D).card := by
  have hh : H ⊆ H+D := subset_add_left H h0
  have no (U : Finset G) (hu : U ⊆ H+D) (he : U = univ) : False := by
    have t := card_le_card hu
    rw [he,card_univ] at t
    exact hp.not_ge t
  have out : ¬D ⊆ H := fun h => no H hh (closed_univ hz hs hg h)
  obtain ⟨a,ha,ha'⟩ := not_subset.mp out
  have hu : H ∪ shift H a ⊆ H+D := union_subset hh (coset_inside ha)
  have out₂ : ¬D ⊆ H ∪ shift H a := by
    intro h
    have ha'' : -a-a ∈ H := by
      rcases mem_union.mp (h (sym a ha)) with hn|hn
      · exact False.elim (ha' (by simpa using hs hz hn))
      · exact mem_shift.mp hn
    exact no _ hu (closed_univ (mem_union_left _ hz) (two_cosets hz hs ha'') hg h)
  obtain ⟨b,hb,hb'⟩ := not_subset.mp out₂
  have apart : Disjoint (H ∪ shift H a) (shift H b) := by
    rw [disjoint_left]
    intro x hx hy
    apply hb'
    rw [mem_union,mem_shift]
    rcases mem_union.mp hx with hm|hm
    · exact .inl (by simpa using hs hm (mem_shift.mp hy))
    · right
      rw [show b-a=x-a-(x-b) by abel]
      exact hs (mem_shift.mp hm) (mem_shift.mp hy)
  have h := card_le_card (union_subset hu (coset_inside hb))
  rw [card_union_of_disjoint apart, card_union_of_disjoint (coset_apart hs ha'),
      shift_card,shift_card] at h
  omega

#print axioms add_closed
#print axioms closed_univ
#print axioms two_cosets
#print axioms coset_inside
#print axioms coset_apart
#print axioms three_cosets


/-- Expansion of the signed set whenever each possible subgroup
    contributes at least v new positions in a single step. -/
theorem ball_growth (h0 : 0 ∈ D) (sym : ∀ d ∈ D, -d ∈ D)
    (hg : AddSubgroup.closure (D : Set G) = ⊤) {x v : ℕ} (hD : x ≤ D.card)
    (speed : ∀ H : Finset G, 0 ∈ H → Subclosed H →
      3*H.card ≤ (H+D).card → v ≤ gain D H) (j : ℕ) :
    min (Fintype.card G) (x+j*v) ≤ ((j+1) • D).card := by
  induction j with
  | zero => simpa using (min_le_right (Fintype.card G) x).trans hD
  | succ j ih =>
    let X := (j+1) • D
    have zero (k : ℕ) : (0 : G) ∈ k • D := by
      induction k with
      | zero => simp
      | succ k h =>
        rw [succ_nsmul]
        exact subset_add_left _ h0 h
    have hX : 0 ∈ X := zero _
    rw [succ_nsmul]
    change min _ _ ≤ (X+D).card
    change min _ _ ≤ X.card at ih
    by_cases hp : (X+D).card < Fintype.card G
    · have hd := (card_le_card (subset_add_right D hX)).trans_lt hp
      obtain ⟨A,ha,ha0⟩ := origin_atom hd
      have hs : Subclosed A := fun _ _ => atom_closed h0 sym ha ha0
      have lower := speed A ha0 hs (three_cosets ha0 hs h0 sym hg ha.test.2)
      have upper := ha.least X ⟨⟨0,hX⟩,hp⟩
      have inc := gain_eq h0 X
      rw [Nat.succ_mul]
      omega
    · exact (min_le_left _ _).trans (le_of_not_gt hp)

omit [Fintype G] in
/-- For small H count the directions outside H. For large H the
    three-coset bound supplies all the growth that is needed. -/
theorem speed_bound {x v c a : ℕ} (h0 : 0 ∈ D) (hD : x ≤ D.card) (hsize : x ≤ 2*c+1)
    (hv : v ≤ max ((2*x+2)/3) (x-1-2*a))
    (cut : ∀ H : Finset G, 0 ∈ H → Subclosed H → H.card < c → (D ∩ H).card ≤ 1+2*a)
    (H : Finset G) (hz : 0 ∈ H) (hs : Subclosed H) (ht : 3*H.card ≤ (H+D).card) :
    v ≤ gain D H := by
  have hl := card_le_card (subset_add_right D hz)
  have hsum := gain_eq h0 H
  by_cases hh : H.card < c
  · have he := card_inter_add_card_union D H
    have hu := card_le_card (union_subset (subset_add_right D hz) (subset_add_left H h0))
    have hi := cut H hz hs hh
    omega
  · omega

#print axioms ball_growth
#print axioms speed_bound

end Arxiv.«2612.03591».Growth
