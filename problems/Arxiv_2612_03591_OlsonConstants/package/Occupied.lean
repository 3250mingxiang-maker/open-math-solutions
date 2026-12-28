/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Omissions
public import Level

/-!
# Equality in packing

If exactly s whole levels are needed and the packing inequality
is sharp, every occupied level consists of an entire fibre.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Packing

open Finset Support

variable {ι : Type*} {A : Finset ι} {w : ι → ℕ} {h s : ℕ}

theorem initial_capacity (positive : ∀ i ∈ A, 0 < w i)
    (cap : ∀ j, (A.filter fun i => w i = j).card ≤ h) (t : ℕ) :
    low A w t ≤ t*h := by
  have hz : low A w 0 = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi => (positive i hi).not_ge)
  exact slot_deficit cap (M := 0) (z := 0) (by simp [hz]) t (Nat.zero_le t)

theorem filled (positive : ∀ i ∈ A, 0 < w i)
    (cap : ∀ j, (A.filter fun i => w i = j).card ≤ h)
    (num : A.card = h*s) (total : 2*∑ i ∈ A, w i = h*s*(s+1)) :
    (∀ i ∈ A, w i ≤ s) ∧ ∀ t : ℕ, 1 ≤ t → t ≤ s →
      (A.filter fun i => w i = t).card = h := by
  have pack := packing_identity (A := A) (P := ∑ i ∈ A, w i) (R := s+1) (h := h) 0
    (by rw [num]; simp [mul_comm]) (by rw [total,Nat.add_sub_cancel]; ring)
  have lower (t : ℕ) (ht : t ≤ s) : t*h ≤ low A w t := by
    have := omissions positive cap pack (J := 0) (le_refl _) (Nat.lt_succ_of_le ht)
    simpa using this
  constructor
  · have he : A.filter (fun i => w i ≤ s) = A := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      rw [num,mul_comm]
      exact lower s le_rfl
    intro i hi
    have : i ∈ A.filter (fun i => w i ≤ s) := by rwa [he]
    exact (mem_filter.mp this).2
  · rintro (_|t) hpos ht
    · omega
    have hl := lower _ ht
    rw [step,Nat.succ_mul] at hl
    have := initial_capacity positive cap t
    have := cap (t+1)
    omega

variable {G : Type*} [AddCommGroup G] [Finite G] {q : ℕ} {p : G →+ ZMod q} {g : ι → G}

theorem complete_fibre (inj : Set.InjOn g A) (hp : ∀ i ∈ A, p (g i) = (w i : ZMod q))
    (positive : ∀ i ∈ A, 0 < w i) (num : A.card = Nat.card p.ker*s)
    (total : 2*∑ i ∈ A, w i = Nat.card p.ker*s*(s+1))
    (i : ι) (hi : i ∈ A) (y : G) (hy : p y = (w i : ZMod q)) :
    ∃ j ∈ A, w j = w i ∧ g j = y := by
  classical
  let _ := Fintype.ofFinite G
  have sub (t : ℕ) : (A.filter fun j => w j = t).image g ⊆
      univ.filter fun x => p x = (t : ZMod q) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,by rw [hp j h₁,h₂]⟩
  have hinj (t : ℕ) : Set.InjOn g (A.filter fun j => w j = t) :=
    inj.mono (by exact_mod_cast filter_subset _ _)
  have cap (t : ℕ) : (A.filter fun j => w j = t).card ≤ Nat.card p.ker := by
    rw [← card_image_of_injOn (hinj t),Nat.card_eq_fintype_card]
    exact (card_le_card (sub t)).trans (fibre_le_kernel _ _ _)
  obtain ⟨ht,hfull⟩ := filled positive cap num total
  have all := eq_of_subset_of_card_le (sub (w i)) (by
    rw [card_image_of_injOn (hinj _),hfull _ (positive i hi) (ht i hi),Nat.card_eq_fintype_card]
    exact fibre_le_kernel _ _ _)
  have mem : y ∈ (A.filter fun j => w j = w i).image g := by
    rw [all]
    exact mem_filter.mpr ⟨mem_univ _,hy⟩
  obtain ⟨j,hj,hg⟩ := mem_image.mp mem
  exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,hg⟩

#print axioms initial_capacity
#print axioms filled
#print axioms complete_fibre

end Arxiv.«2612.03591».Packing
