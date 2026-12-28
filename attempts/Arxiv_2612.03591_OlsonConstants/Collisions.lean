/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Reference

/-!
# Many pairs from two disjoint ranges of heights
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {q : ℕ} {p : G →+ ZMod q} {r : ℤ} {t : ℕ}
  {I J S : Finset G} {f : G → G × ℤ}

omit [DecidableEq G] in
theorem slot_count (onto : Function.Surjective p) (X : Finset (G × ℤ))
    (band : ∀ y ∈ X, r < y.2 ∧ y.2 ≤ r+t ∧ p y.1 = (y.2 : ZMod q)) :
    X.card ≤ t*Nat.card p.ker := by
  classical
  choose a ha using onto
  let H := univ.filter (fun g : G => p g = 0)
  have hH : H.card ≤ Nat.card p.ker := by
    rw [Nat.card_eq_fintype_card]
    exact fibre_le_kernel p univ 0
  have he : (Ioc r (r+t)).card = t := by rw [Int.card_Ioc]; omega
  let F : G × ℤ → ℤ × G := fun y => (y.2,y.1-a (y.2 : ZMod q))
  apply le_trans _ (Nat.mul_le_mul he.le hH)
  rw [← card_product]
  apply card_le_card_of_injOn F
  · intro y hy
    obtain ⟨hl,hu,eq⟩ := band _ hy
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,mem_filter.mpr
      ⟨mem_univ _,by change p (y.1-_) = _; rw [map_sub,ha,eq,sub_self]⟩⟩
  · rintro ⟨x,i⟩ _ ⟨y,j⟩ _ e
    simp only [F,Prod.mk.injEq] at e
    obtain ⟨rfl,h⟩ := e
    exact Prod.ext (sub_left_injective h) rfl

omit [Fintype G] in
theorem pair_count (z : G × ℤ) (sub : I ⊆ S) (sub' : J ⊆ S)
    (dis : Disjoint I J) :
    (I.image f ∩ J.image (fun i => z-f i)).card ≤ (reps S f z).card := by
  let X := I.image f ∩ J.image (fun i => z-f i)
  have pick (y : G × ℤ) (hy : y ∈ X) :
      ∃ i j, i ∈ I ∧ j ∈ J ∧ f i = y ∧ z-f j = y := by
    obtain ⟨a,b⟩ := mem_inter.mp hy
    obtain ⟨i,hi,ei⟩ := mem_image.mp a
    obtain ⟨j,hj,ej⟩ := mem_image.mp b
    exact ⟨i,j,hi,hj,ei,ej⟩
  choose! s t hs ht es et using pick
  apply card_le_card_of_injOn (fun y => ({s y,t y} : Finset G))
  · intro y hy
    have hi := hs y hy
    have hj := ht y hy
    have ne : s y ≠ t y := fun he => disjoint_left.mp dis hi (he.symm ▸ hj)
    refine mem_reps.mpr ⟨insert_subset (sub hi) (singleton_subset_iff.mpr (sub' hj)),?_⟩
    rw [sum_pair ne,es y hy]
    exact (eq_sub_iff_add_eq.mp (et y hy).symm)
  · intro y hy w hw eq
    change ({s y,t y} : Finset G) = {s w,t w} at eq
    have me : s y ∈ ({s w,t w} : Finset G) := by rw [← eq]; exact mem_insert_self _ _
    rcases mem_insert.mp me with h | h
    · exact (es y hy).symm.trans ((congrArg f h).trans (es w hw))
    have ne := disjoint_left.mp dis (hs y hy)
    exact (ne ((mem_singleton.mp h).symm ▸ ht w hw)).elim

theorem reflected_count (onto : Function.Surjective p)
    (z : G × ℤ) (sub : I ⊆ S) (sub' : J ⊆ S)
    (inj : Set.InjOn f S)
    (lo : ∀ i ∈ I, r < (f i).2 ∧ (f i).2 ≤ r+t ∧ p (f i).1 = ((f i).2 : ZMod q))
    (up : ∀ i ∈ J, r < (z-f i).2 ∧ (z-f i).2 ≤ r+t ∧ p (z-f i).1 = ((z-f i).2 : ZMod q))
    (enough : t*Nat.card p.ker+2 ≤ I.card+J.card) :
    2 ≤ (I.image f ∩ J.image (fun i => z-f i)).card := by
  let T := I.image f ∪ J.image (fun i => z-f i)
  have size : T.card ≤ t*Nat.card p.ker := by
    apply slot_count (r := r) onto
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact lo i hi
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact up i hi
  have ji : Set.InjOn (fun i => z-f i) J :=
    fun _ hi _ hj e => inj (sub' hi) (sub' hj) (sub_right_injective e)
  have ii : Set.InjOn f I := fun _ hi _ hj e => inj (sub hi) (sub hj) e
  have he := card_inter_add_card_union (I.image f) (J.image (fun i => z-f i))
  rw [card_image_of_injOn ii,card_image_of_injOn ji] at he
  unfold T at size
  omega

theorem reflected_pair (onto : Function.Surjective p)
    (z : G × ℤ) (sub : I ⊆ S) (sub' : J ⊆ S) (dis : Disjoint I J)
    (inj : Set.InjOn f S)
    (lo : ∀ i ∈ I, r < (f i).2 ∧ (f i).2 ≤ r+t ∧ p (f i).1 = ((f i).2 : ZMod q))
    (up : ∀ i ∈ J, r < (z-f i).2 ∧ (z-f i).2 ≤ r+t ∧ p (z-f i).1 = ((z-f i).2 : ZMod q))
    (enough : t*Nat.card p.ker+2 ≤ I.card+J.card) :
    2 ≤ (reps S f z).card := by
  exact (reflected_count onto z sub sub' inj lo up enough).trans (pair_count z sub sub' dis)

#print axioms slot_count
#print axioms pair_count
#print axioms reflected_count
#print axioms reflected_pair

end Arxiv.«2612.03591».Threshold
