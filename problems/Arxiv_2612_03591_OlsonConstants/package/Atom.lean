/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Step

/-!
# Smallest sets of minimal expansion

For a symmetric set D containing zero, every smallest nonempty set with
minimum one-step expansion and a proper sumset is a coset. This form of
the atom argument suffices for the uniform word estimate in effective.md.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def eligible (D X : Finset G) : Prop := X.Nonempty ∧ (X+D).card < Fintype.card G

def gain (D X : Finset G) : ℕ := (X+D).card - X.card

structure Atom (D A : Finset G) : Prop where
  test : eligible D A
  least : ∀ X, eligible D X → gain D A ≤ gain D X
  small : ∀ X, eligible D X → gain D X ≤ gain D A → A.card ≤ X.card

variable {D A B : Finset G}

theorem exists_atom (h : D.card < Fintype.card G) : ∃ A, Atom D A := by
  classical
  let U := (univ : Finset (Finset G)).filter (eligible D)
  have hu : ({0} : Finset G) ∈ U := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,singleton_nonempty _,by rwa [singleton_zero,zero_add]⟩
  obtain ⟨Q,hq,least⟩ := exists_min_image U (gain D) ⟨_,hu⟩
  let V := U.filter fun X => gain D X = gain D Q
  have hv : Q ∈ V := mem_filter.mpr ⟨hq,rfl⟩
  obtain ⟨A,ha,small⟩ := exists_min_image V Finset.card ⟨_,hv⟩
  obtain ⟨hau,he⟩ := mem_filter.mp ha
  refine ⟨A,(mem_filter.mp hau).2,?_,?_⟩
  · intro X hx
    exact he.le.trans (least X (mem_filter.mpr ⟨mem_univ _,hx⟩))
  · intro X hx hle
    have xu : X ∈ U := mem_filter.mpr ⟨mem_univ _,hx⟩
    exact small X (mem_filter.mpr ⟨xu,le_antisymm (hle.trans he.le) (least X xu)⟩)

omit [Fintype G] in
theorem gain_eq (hz : 0 ∈ D) (X : Finset G) : X.card + gain D X = (X+D).card := by
  have hs : X ⊆ X+D := by
    intro x hx
    simpa using add_mem_add hx hz
  exact Nat.add_sub_of_le (card_le_card hs)

theorem exterior (sym : ∀ d ∈ D, -d ∈ D) (ha : eligible D A) :
    eligible D (A+D)ᶜ ∧ gain D (A+D)ᶜ ≤ gain D A := by
  have h : (A+D)ᶜ + D ⊆ Aᶜ := by
    intro x hx
    obtain ⟨y,hy,d,hd,rfl⟩ := mem_add.mp hx
    refine mem_compl.mpr fun hbad => (mem_compl.mp hy) ?_
    simpa using add_mem_add hbad (sym d hd)
  have hc := card_le_card h
  have h₁ := ha.2
  have h₂ := card_pos.mpr ha.1
  have h₃ := card_le_univ A
  rw [card_compl] at hc
  refine ⟨⟨card_pos.mp ?_, by omega⟩,?_⟩
  · rw [card_compl]
    omega
  · unfold gain
    rw [card_compl]
    omega

theorem atom_size (sym : ∀ d ∈ D, -d ∈ D) (ha : Atom D A) :
    A.card + (A+D).card ≤ Fintype.card G := by
  obtain ⟨ok,small⟩ := exterior sym ha.test
  have h := ha.small _ ok small
  rw [card_compl] at h
  have := ha.test.2
  omega

theorem atom_meet (hz : 0 ∈ D) (sym : ∀ d ∈ D, -d ∈ D)
    (ha : Atom D A) (hb : Atom D B) (common : (A ∩ B).Nonempty) : A = B := by
  have h₁ := atom_size sym ha
  have h₂ := atom_size sym hb
  have hg := le_antisymm (ha.least B hb.test) (hb.least A ha.test)
  have hi : eligible D (A ∩ B) :=
    ⟨common, (card_le_card (add_subset_add_right inter_subset_left)).trans_lt ha.test.2⟩
  have hk := ha.least _ hi
  have hpos := card_pos.mpr common
  have ha' := gain_eq hz A
  have hb' := gain_eq hz B
  have hi' := gain_eq hz (A ∩ B)
  have hu' := gain_eq hz (A ∪ B)
  have h₃ := card_inter_add_card_union A B
  have h₄ := card_inter_add_card_union (A+D) (B+D)
  have h₅ : ((A ∩ B)+D).card ≤ ((A+D) ∩ (B+D)).card := card_le_card inter_add_subset
  rw [← union_add] at h₄
  have hu : eligible D (A ∪ B) := ⟨ha.test.1.mono subset_union_left,by omega⟩
  have hold := ha.least _ hu
  have gsmall : gain D (A ∩ B) ≤ gain D A := by omega
  have left := eq_of_subset_of_card_le inter_subset_left (ha.small _ hi gsmall)
  have right := eq_of_subset_of_card_le inter_subset_right (hb.small _ hi (by omega))
  exact left.symm.trans right

theorem move_atom (ha : Atom D A) (x : G) : Atom D ({x}+A) := by
  have same : (({x}+A)+D).card = (A+D).card := by rw [add_assoc, card_singleton_add]
  have he : gain D ({x}+A) = gain D A := by rw [gain, same, card_singleton_add, gain]
  refine ⟨⟨?_,same.trans_lt ha.test.2⟩,?_,?_⟩
  · exact card_pos.mp ((card_singleton_add x A).symm ▸ card_pos.mpr ha.test.1)
  · intro X hX
    rw [he]
    exact ha.least X hX
  · intro X hX h
    rw [he] at h
    rw [card_singleton_add]
    exact ha.small X hX h

theorem origin_atom (h : D.card < Fintype.card G) :
    ∃ A, Atom D A ∧ 0 ∈ A := by
  obtain ⟨X,hX⟩ := exists_atom h
  obtain ⟨x,hx⟩ := hX.test.1
  exact ⟨_,move_atom hX (-x),mem_add.mpr ⟨_,mem_singleton_self _,_,hx,neg_add_cancel _⟩⟩

theorem atom_translation (hz : 0 ∈ D) (sym : ∀ d ∈ D, -d ∈ D)
    (ha : Atom D A) (ha0 : 0 ∈ A) {x : G} (hx : x ∈ A) :
    ({x} : Finset G)+A = A := by
  have hm : x ∈ ({x} : Finset G)+A := mem_add.mpr ⟨_,mem_singleton_self _,_,ha0,add_zero _⟩
  exact atom_meet hz sym (move_atom ha x) ha ⟨_,mem_inter.mpr ⟨hm,hx⟩⟩

theorem atom_closed (hz : 0 ∈ D) (sym : ∀ d ∈ D, -d ∈ D)
    (ha : Atom D A) (ha0 : 0 ∈ A) {x y : G} (hx : x ∈ A) (hy : y ∈ A) :
    x-y ∈ A := by
  have h : x ∈ ({y} : Finset G)+A := by rw [atom_translation hz sym ha ha0 hy]; exact hx
  obtain ⟨t,ht,u,hu,he⟩ := mem_add.mp h
  rw [mem_singleton.mp ht] at he
  rw [← he,add_sub_cancel_left]
  exact hu

#print axioms exists_atom
#print axioms gain_eq
#print axioms exterior
#print axioms atom_size
#print axioms atom_meet
#print axioms move_atom
#print axioms origin_atom
#print axioms atom_translation
#print axioms atom_closed

end Arxiv.«2612.03591».Growth
