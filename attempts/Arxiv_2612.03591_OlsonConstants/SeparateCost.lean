/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Overhead
public import Bands

/-!
# The weight paid for leaving slots vacant below a cut
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Packing

variable {ι : Type*} {A S : Finset ι} {w : ι → ℕ} {h s d : ℕ}

theorem high_cost (pos : 0 < h) (sub : S ⊆ A) (lo : ∀ x ∈ S, s < w x)
    (cap : ∀ i, (A.filter fun x => w x = i).card ≤ h) :
    S.card*S.card+h*S.card+2*h*s*S.card ≤ 2*h*∑ x ∈ S, w x := by
  let r := S.card%h
  let k := S.card/h
  have size : S.card = h*k+r := (Nat.div_add_mod _ _).symm
  have rem : r < h := Nat.mod_lt _ pos
  have cost := cheapest_positions S (fun x => w x-s) h k r
    (by intro i hi; have := lo i hi; omega) (by
      intro i
      apply le_trans (card_le_card ?_) (cap (i+s))
      intro x hx
      obtain ⟨hx,eq⟩ := mem_filter.mp hx
      have := lo x hx
      exact mem_filter.mpr ⟨sub hx,by omega⟩) size
  have bound := height_capacity (k := S.card) (a := 0) (by rw [zero_add]; exact size) cost
  have he : (∑ i ∈ S, (w i-s)) + S.card*s = ∑ i ∈ S, w i := by
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel (lo i hi).le
  simp only [zero_mul,mul_zero,add_zero] at bound
  nlinarith only [bound,Nat.mul_le_mul_right r rem.le,
    congrArg (fun x => 2*h*x) he]

theorem separate_cost (pos : 0 < h) (positive : ∀ i ∈ A, 0 < w i)
    (cap : ∀ i, (A.filter fun x => w x = i).card ≤ h)
    (holes : low A w s+d = s*h) :
    A.card*A.card+h*A.card+2*d*(A.card-low A w s) ≤ 2*h*∑ i ∈ A, w i := by
  classical
  let T := A.filter fun i => w i ≤ s
  let V := A \ T
  have sub : T ⊆ A := filter_subset _ _
  have eq : V.card+T.card = A.card := card_sdiff_add_card_eq_card sub
  have cover : T ∪ V = A := union_sdiff_of_subset sub
  have lo := high_cost (s := 0) pos sub (fun i hi => positive i (sub hi)) cap
  have hi := high_cost (S := V) (s := s) pos sdiff_subset (by
    intro i hi
    obtain ⟨hi,notin⟩ := mem_sdiff.mp hi
    exact lt_of_not_ge fun he => notin (mem_filter.mpr ⟨hi,he⟩)) cap
  change T.card + d = s*h at holes
  change A.card*A.card+h*A.card+2*d*(A.card-T.card) ≤ _
  have tot : ∑ i ∈ A, w i = (∑ i ∈ T, w i) + ∑ i ∈ V, w i := by
    exact cover ▸ sum_union (show Disjoint T V from disjoint_sdiff)
  rw [tot,← eq,Nat.add_sub_cancel]
  nlinarith only [hi,lo,congrArg (fun x => 2*V.card*x) holes]

#print axioms high_cost
#print axioms separate_cost

end Arxiv.«2612.03591».Threshold
