/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Bands

/-!
# Restoring terms by nondecreasing height
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage Packing

variable {G : Type} [DecidableEq G]
  {A B S : Finset G} {f : G → G × ℤ} {i : G} {h u s v R P J : ℕ}

def Next (A B : Finset G) (f : G → G × ℤ) (i : G) : Prop :=
  i ∈ A ∧ i ∉ B ∧ ∀ j ∈ A, j ∉ B → ht f i ≤ ht f j

theorem restore_ordered (H : Finset G → Prop) (sub : S ⊆ A) (init : H S)
    (step : ∀ B, S ⊆ B → B ⊆ A → H B → ∀ i, Next A B f i → H (insert i B)) : H A := by
  suffices ∀ n : ℕ, ∀ B : Finset G, S ⊆ B → B ⊆ A → H B → A.card ≤ B.card+n → H A from
    this A.card S Subset.rfl sub init (by omega)
  intro n
  induction n with
  | zero =>
    intro B _ hb good le
    rw [eq_of_subset_of_card_le hb (by omega)] at good
    exact good
  | succ n ih =>
    intro B hs hb good size
    by_cases same : A ⊆ B
    · rw [Subset.antisymm same hb]
      exact good
    obtain ⟨x,hx,hne⟩ := not_subset.mp same
    obtain ⟨i,hi,least⟩ := exists_min_image (A \ B) (ht f) ⟨x,mem_sdiff.mpr ⟨hx,hne⟩⟩
    obtain ⟨has,fresh⟩ := mem_sdiff.mp hi
    have next : Next A B f i := ⟨has,fresh,fun j hj hn => least j (mem_sdiff.mpr ⟨hj,hn⟩)⟩
    exact ih _ (hs.trans (subset_insert _ _)) (insert_subset has hb)
      (step B hs hb good i next) (by rw [card_insert_of_notMem fresh]; omega)

def added (B : Finset G) (f : G → G × ℤ) (S : Finset G) : Finset G := exterior B f \ S

theorem preceding (next : Next A B f i) (lt : v < ht f i) :
    low (exterior A f) (ht f) v ≤ S.card + (added B f S).card := by
  refine le_trans (card_le_card (t := S ∪ added B f S) ?_) (card_union_le _ _)
  intro j hj
  obtain ⟨hj,low⟩ := mem_filter.mp hj
  obtain ⟨ha,pos⟩ := mem_filter.mp hj
  have hb : j ∈ B := by
    by_contra miss
    exact (low.trans_lt lt).not_ge (next.2.2 j ha miss)
  exact mem_union.mpr (or_iff_not_imp_left.mpr
    (fun hn => mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb,pos⟩,hn⟩))

theorem before_count (next : Next A B f i)
    (chart : Chart A f h R P J) (dense : Dense A f h u 9) (time : v ≤ u)
    (lt : v < ht f i) (s : ℕ) :
    v*h ≤ s*h + (added B f (band A f 0 s)).card+9 := by
  have h₁ := preceding (S := band A f 0 s) next lt
  have h₂ := chart_upto chart dense time
  have h₃ := band_upper chart s
  omega

variable [AddCommGroup G]

theorem added_cost (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (sb : band A f 0 s ⊆ B) (ba : B ⊆ A) :
    (s+1 : ℤ)*(added B f (band A f 0 s)).card ≤
      weight B f - weight (band A f 0 s) f := by
  let S := band A f 0 s
  have hs : S ⊆ exterior B f := by
    intro j hj
    have := (band_bounds hj).2.1
    exact mem_filter.mpr ⟨sb hj,by omega⟩
  have subtotal : (s+1)*(added B f S).card ≤ ∑ i ∈ added B f S, ht f i := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hb,miss⟩ := mem_sdiff.mp hi
    obtain ⟨has,pos⟩ := mem_filter.mp hb
    by_contra! le
    exact miss (mem_filter.mpr ⟨ba has,by unfold ht at *; omega,by omega⟩)
  have eq : (∑ i ∈ added B f S, ht f i) + ∑ i ∈ S, ht f i =
      ∑ i ∈ exterior B f, ht f i := sum_sdiff hs
  have full : weight S f = ((∑ i ∈ S, ht f i : ℕ) : ℤ) :=
    weight_sum (fun i hi => nn i (ba (sb hi)))
  change (s+1 : ℤ)*(added B f S).card ≤ weight B f - weight S f
  rw [weight_exterior (fun i hi => nn i (ba hi)),full,le_sub_iff_add_le]
  exact_mod_cast (Nat.add_le_add_right subtotal _).trans_eq eq

#print axioms restore_ordered
#print axioms preceding
#print axioms before_count
#print axioms added_cost

end Arxiv.«2612.03591».Threshold
