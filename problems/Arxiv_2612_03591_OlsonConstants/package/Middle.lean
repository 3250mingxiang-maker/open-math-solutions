/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Terminal

/-!
# Extending a seed through a reserve and then all unused terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} {p : G →+ ZMod q}
  {A S R : Finset G} {f : G → G × ℤ} {l u B L : ℤ}

theorem weight_union (f : G → G × ℤ) (dis : Disjoint S R) :
    weight (S ∪ R) f = weight S f + weight R f := by
  simp only [weight,sum_union dis,Prod.snd_add]

omit [DecidableEq G] in
theorem weight_of_range (S : Finset G) (f : G → G × ℤ) (l u : ℤ)
    (size : ∀ i ∈ S, l ≤ (f i).2 ∧ (f i).2 ≤ u) :
    S.card*l ≤ weight S f ∧ weight S f ≤ S.card*u := by
  have low := sum_le_sum (s := S) (fun i hi => (size i hi).1)
  have high := sum_le_sum (s := S) (fun i hi => (size i hi).2)
  change S.card*l ≤ AddMonoidHom.snd G ℤ (∑ i ∈ S, f i) ∧
    AddMonoidHom.snd G ℤ (∑ i ∈ S, f i) ≤ S.card*u
  rw [map_sum]
  change S.card*l ≤ (∑ i ∈ S, (f i).2) ∧ (∑ i ∈ S, (f i).2) ≤ S.card*u
  simpa only [sum_const,nsmul_eq_mul] using And.intro low high

theorem add_unused (hp : Compatible p A f) (sub : S ⊆ A)
    (nn : ∀ i ∈ A, 0 ≤ (f i).2) (seed : Covers p S f l u)
    (short : ∀ i ∈ A, i ∉ S → (f i).2 ≤ u-l+1) :
    Covers p A f l (u + (weight A f - weight S f)) := by
  refine restore_ordered (f := f) (fun D => Covers p D f l (u + (weight D f - weight S f)))
    sub (by simpa using seed) ?_
  intro D sd da prev i next
  have low := weight_mono (fun i hi => nn i (da hi)) sd
  have hi := short i next.1 (fun h => next.2.1 (sd h))
  rw [weight_insert next.2.1,add_sub_right_comm,← add_assoc]
  exact Coverage.extend prev next.2.1 (hp i next.1) (by omega)

theorem seed_complete (hp : Compatible p A f) (sub : S ⊆ A)
    (nn : ∀ i ∈ A, 0 ≤ (f i).2) (seed : Covers p S f l u)
    (short : ∀ i ∈ A, i ∉ S → (f i).2 ≤ u-l+1)
    (cost : 2*(weight S f-u) ≤ weight A f) (le : l ≤ B) :
    Covers p A f B (weight A f-B) := by
  have hi := add_unused hp sub nn seed short
  have meet : (∑ i ∈ A, f i).2 ≤ 2*(u + (weight A f - weight S f))+1 := by
    change weight A f ≤ _
    omega
  exact (finish_seed hi hp meet).restrict le (sub_le_sub_left le _)

theorem seed_reserved (hp : Compatible p A f) (sub : S ⊆ A)
    (nn : ∀ i ∈ A, 0 ≤ (f i).2) (seed : Covers p S f l u)
    (hr : R ⊆ A) (dis : Disjoint S R) (fit : ∀ i ∈ R, (f i).2 ≤ u-l+1)
    (enough : L ≤ u-l+1+weight R f) (short : ∀ i ∈ A, (f i).2 ≤ L)
    (cost : 2*(weight S f-u) ≤ weight A f) (le : l ≤ B) :
    Covers p A f B (weight A f-B) := by
  have hsr := union_subset sub hr
  have hi := add_unused (fun i hi => hp i (hsr hi)) subset_union_left
    (fun i hi => nn i (hsr hi)) seed
    (fun i hi h => fit i ((mem_union.mp hi).resolve_left h))
  refine seed_complete hp hsr nn hi ?_ ?_ le
  · intro i h _
    have := short i h
    rw [weight_union f dis]
    omega
  · omega

#print axioms weight_union
#print axioms weight_of_range
#print axioms add_unused
#print axioms seed_complete
#print axioms seed_reserved

end Arxiv.«2612.03591».Threshold
