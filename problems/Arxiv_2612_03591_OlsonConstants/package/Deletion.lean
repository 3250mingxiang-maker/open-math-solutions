/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Support

/-!
# Boundaries for deletion

The weights are indexed. This allows several distinct positions with the same
image in a quotient. Both exceptional sums can be removed before measuring
the boundary. Translation here acts on the left.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Support

open Finset

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]

def shift (X : Finset G) (a : G) : Finset G := X.image (a + ·)

def boundary (X : Finset G) (a : G) : ℕ := (shift X a \ X).card

theorem shift_card (X : Finset G) (a : G) : (shift X a).card = X.card :=
  card_image_of_injective _ (add_right_injective a)

theorem mem_shift {X : Finset G} {a x : G} : x ∈ shift X a ↔ x-a ∈ X := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,by abel⟩

theorem boundary_inter (X : Finset G) (a : G) :
    boundary X a + (X ∩ shift X a).card = X.card := by
  unfold boundary
  rw [inter_comm, card_sdiff_add_card_inter, shift_card]

theorem boundary_neg (X : Finset G) (a : G) :
    boundary X (-a) = boundary X a := by
  have he : shift (X ∩ shift X (-a)) a = X ∩ shift X a := by
    ext x
    simp only [mem_shift, mem_inter, sub_neg_eq_add, sub_add_cancel, and_comm]
  have hc := congrArg Finset.card he
  rw [shift_card] at hc
  have := boundary_inter X a
  have := boundary_inter X (-a)
  omega

theorem boundary_compl [Fintype G] (X : Finset G) (a : G) :
    boundary Xᶜ a = boundary X a := by
  have he : shift Xᶜ a \ Xᶜ = X \ shift X a := by
    ext x
    simp [mem_shift,and_comm]
  have h := card_sdiff_add_card_inter X (shift X a)
  have := boundary_inter X a
  change (shift Xᶜ a \ Xᶜ).card = _
  rw [he]
  omega

theorem boundary_add (X : Finset G) (a b : G) :
    boundary X (a+b) ≤ boundary X a + boundary X b := by
  have h : shift X (a+b) \ X ⊆ (shift X a \ X) ∪ shift (shift X b \ X) a := by
    intro x hx
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    by_cases hxa : x ∈ shift X a
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxa,hv⟩)
    · refine mem_union_right _ (mem_shift.mpr (mem_sdiff.mpr ⟨mem_shift.mpr ?_, ?_⟩))
      · rw [sub_sub]
        exact mem_shift.mp hu
      · exact mt mem_shift.mpr hxa
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [shift_card]
  exact le_rfl

/-- No nonempty indexed subfamily adds to zero. -/
def FreeWeights (A : Finset ι) (w : ι → G) : Prop :=
  ∀ T ⊆ A, T.Nonempty → ∑ i ∈ T, w i ≠ 0

/-- Delete the sums of the empty and full subfamilies. -/
def core (A : Finset ι) (w : ι → G) : Finset G :=
  sums A w \ {0, ∑ i ∈ A, w i}

variable {A : Finset ι} {w : ι → G}

theorem core_card (ha : FreeWeights A w) (hne : A.Nonempty) :
    (core A w).card + 2 = (sums A w).card := by
  have hf : (∑ i ∈ A, w i) ≠ 0 := ha _ (Subset.refl _) hne
  have hs : ({0, ∑ i ∈ A, w i} : Finset G) ⊆ sums A w := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact zero_mem_sums A w
    · rw [mem_singleton.mp h]
      exact mem_sums.mpr ⟨_,Subset.refl _,rfl⟩
  have h := card_sdiff_add_card_eq_card hs
  simpa [core,hf.symm] using h

variable [DecidableEq ι]

theorem core_mem_of_proper (ha : FreeWeights A w)
    {T : Finset ι} (ht : T ⊆ A) (htn : T.Nonempty) (htp : (A \ T).Nonempty) :
    (∑ i ∈ T, w i) ∈ core A w := by
  refine mem_sdiff.mpr ⟨mem_sums.mpr ⟨_,ht,rfl⟩, ?_⟩
  rw [mem_insert, mem_singleton]
  refine not_or.mpr ⟨ha _ ht htn, fun he => ha _ sdiff_subset htp ?_⟩
  have hu := sum_sdiff ht (f := w)
  rw [he] at hu
  exact add_right_cancel (hu.trans (zero_add _).symm)

theorem deletion_core {j : ι} (hj : j ∉ A)
    (hjf : FreeWeights (insert j A) w) :
    shift (core A w) (w j) ⊆ core (insert j A) w ∩ shift (core (insert j A) w) (w j) := by
  rintro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hother⟩ := mem_sdiff.mp hx
  obtain ⟨T,ht,rfl⟩ := mem_sums.mp hx
  have hne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hother
    exact hother (mem_insert_self _ _)
  have hproper : (A \ T).Nonempty := by
    by_contra h
    have he := Subset.antisymm ht (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h))
    exact hother (mem_insert_of_mem (mem_singleton.mpr (by rw [he])))
  have hjt := mt (@ht j) hj
  apply mem_inter.mpr
  constructor
  · rw [← sum_insert hjt]
    refine core_mem_of_proper hjf (insert_subset_insert j ht) (insert_nonempty _ _) ?_
    obtain ⟨i,hi⟩ := hproper
    obtain ⟨hia,hit⟩ := mem_sdiff.mp hi
    have hij : i ≠ j := fun e => hj (e ▸ hia)
    exact ⟨i,mem_sdiff.mpr ⟨mem_insert_of_mem hia, by simp [hit,hij]⟩⟩
  · exact mem_image.mpr ⟨_,core_mem_of_proper hjf (ht.trans (subset_insert _ _)) hne
      ⟨j,mem_sdiff.mpr ⟨mem_insert_self _ _,hjt⟩⟩,rfl⟩

theorem deletion_loss {j : ι} (hj : j ∉ A) (hne : A.Nonempty)
    (ha : FreeWeights (insert j A) w) :
    boundary (core (insert j A) w) (w j) + (sums A w).card ≤
      (sums (insert j A) w).card := by
  have hb : FreeWeights A w := fun T ht => ha _ (ht.trans (subset_insert _ _))
  have h := card_le_card (deletion_core hj ha)
  rw [shift_card] at h
  have hi := boundary_inter (core (insert j A) w) (w j)
  have hc := core_card hb hne
  have hc' := core_card ha (insert_nonempty _ _)
  omega


theorem total_overlap (X D : Finset G) (hz : 0 ∉ D) :
    (∑ a ∈ D, (X ∩ shift X a).card) ≤ X.card * (X.card - 1) := by
  have one (a : G) : (X ∩ shift X a).card =
      ∑ y ∈ X, if y-a ∈ X then 1 else 0 := by
    have he : X ∩ shift X a = X.filter fun y => y-a ∈ X := by
      ext x
      simp [mem_shift]
    rw [he, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have point (y : G) (hy : y ∈ X) :
      (∑ a ∈ D, if y-a ∈ X then 1 else 0) ≤ X.card-1 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_erase_of_mem hy]
    apply card_le_card_of_injOn (fun a => y-a)
    · intro a ha
      have h := mem_filter.mp ha
      exact mem_erase.mpr ⟨fun he => hz ((sub_eq_self.mp he) ▸ h.1),h.2⟩
    · exact fun _ _ _ _ he => sub_right_injective he
  simp_rw [one]
  rw [sum_comm]
  exact (sum_le_sum point).trans (by rw [sum_const, smul_eq_mul])

theorem boundary_average (X D : Finset G) (hz : 0 ∉ D) :
    D.card * X.card ≤ (∑ a ∈ D, boundary X a) + X.card * (X.card - 1) := by
  have h := sum_congr (s₁ := D) (s₂ := D) rfl (fun a _ => boundary_inter X a)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  exact h.ge.trans (Nat.add_le_add_left (total_overlap X D hz) _)

theorem boundary_words (X D : Finset G) (hz : 0 ∉ D)
    (hsize : D.card+1 = 2 * X.card) (length : G → ℕ) (d : ℕ)
    (h : ∀ a ∈ D, boundary X a ≤ length a * d) :
    X.card^2 ≤ (∑ a ∈ D, length a) * d := by
  have ha := boundary_average X D hz
  have hb := sum_le_sum h
  rw [← sum_mul] at hb
  have hx : X.card * (X.card-1) + X.card = X.card * X.card := by
    simpa [mul_add] using congrArg (X.card * ·) (show X.card-1+1=X.card by omega)
  nlinarith [congrArg (· * X.card) hsize]

#print axioms total_overlap
#print axioms boundary_average
#print axioms boundary_words


#print axioms shift_card
#print axioms mem_shift
#print axioms boundary_inter
#print axioms boundary_neg
#print axioms boundary_compl
#print axioms boundary_add
#print axioms core_card
#print axioms core_mem_of_proper
#print axioms deletion_core
#print axioms deletion_loss

end Arxiv.«2612.03591».Support
