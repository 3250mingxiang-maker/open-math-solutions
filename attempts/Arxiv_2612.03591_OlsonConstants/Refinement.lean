/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Ordered
public import BandSize
public import Crossing

/-!
# Building the smaller endpoint from the first height count
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A B : Finset G} {f : G → G × ℤ} {i : G}
  {h u s t R P J : ℕ} {q : ℕ} {p : G →+ ZMod q}

theorem insertion_room (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (cut : Cut A.card h u s t) (chart : Chart A f h R P J) (dense : Dense A f h u 9)
    (maxi : h*(R+J) ≤ 7*A.card) (sb : band A f 0 s ⊆ B) (ba : B ⊆ A)
    (next : Next A B f i) :
    (f i).2 ≤ 2*(s : ℤ)+1-2*t + (weight B f - weight (band A f 0 s) f) - (2*t+1) + 1 := by
  let d := ht f i
  let w := (added B f (band A f 0 s)).card
  have cost : (s+1 : ℤ)*w ≤ weight B f - weight (band A f 0 s) f := added_cost nn sb ba
  have inc : (w : ℤ) ≤ weight B f - weight (band A f 0 s) f := by nlinarith
  have hi : (f i).2 ≤ d := by unfold d ht; omega
  have hts : 4*t ≤ s := (Nat.le_add_right _ _).trans cut.enough
  by_cases now : d ≤ s
  · omega
  by_cases tall : d ≤ u
  · have before : (d-1)*h ≤ s*h+w+9 := before_count next chart dense
      (show d-1 ≤ u by omega) (show d-1 < d by omega) s
    have := cut_overflow cut (by omega : s < d) before
    omega
  have count := before_count next chart dense le_rfl (show u < d by omega) s
  have hu : d ≤ (s+1)*w := (chart_bound chart i next.1).trans (cut_width cut maxi count)
  have hl : (d : ℤ) ≤ (s+1 : ℤ)*w := by exact_mod_cast hu
  omega

omit [DecidableEq G] in
theorem seed_weight (chart : Chart A f h R P J) (s : ℕ) :
    weight (band A f 0 s) f ≤ ((s*h : ℕ) : ℤ)*s := by
  let S := band A f 0 s
  have hu : (∑ i ∈ S, ht f i) ≤ s*h*s := by
    have before : (∑ i ∈ S, ht f i) ≤ ∑ _ ∈ S, s := by
      apply sum_le_sum
      intro i hi
      have := (mem_filter.mp hi).2
      omega
    rw [sum_const,smul_eq_mul] at before
    exact before.trans (Nat.mul_le_mul_right s (band_upper chart s))
  have nn : ∀ i ∈ S, 0 ≤ (f i).2 := by
    intro i hi
    have := (band_bounds hi).2.1
    omega
  rw [weight_sum nn]
  unfold ht at hu
  exact_mod_cast hu

theorem refined [Fintype G] (onto : Function.Surjective p)
    (hk : h = Nat.card p.ker) (cap : 2*zeros A f ≤ h)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (cut : Cut A.card h u s t) (chart : Chart A f h R P J) (dense : Dense A f h u 9)
    (maxi : h*(R+J) ≤ 7*A.card) :
    Covers p A f (2*t+1) (weight A f-(2*t+1)) := by
  let S := band A f 0 s
  let l : ℤ := 2*t+1
  let b : ℤ := 2*s+1-2*t
  obtain ⟨hp,nn,_,I,hr,eq⟩ := align
  have nn' : ∀ i ∈ A, 0 ≤ (f i).2 := fun i hi => (nn i hi).1
  have inj : Set.InjOn f A := by
    intro i hi j hj e
    apply injective_signs ha I hi hj
    rw [← eq]
    exact congrArg Prod.fst e
  have seed : Covers p S f l b :=
    cross chart dense hk onto hp inj (cut_space cut).1 cut.lower
  let H := fun B => Covers p B f l (b+(weight B f-weight S f))
  have init : H S := by simpa [H] using seed
  have result : H A := by
    apply restore_ordered (f := f) H (filter_subset _ _) init
    intro D hs hd old i next
    have gap := insertion_room nn' cut chart dense maxi hs hd next
    have new := Coverage.extend old next.2.1 (hp i next.1) gap
    unfold H
    rw [weight_insert next.2.1,add_sub_right_comm,← add_assoc]
    exact new
  have cheap : Cheap A.card h (zeros A f) (weight A f) := by
    rw [chart_weight nn' chart]
    have := chart.cheap
    unfold Cheap at this ⊢
    nlinarith
  have mid := seed_midpoint cut cap cheap
  have hs : weight S f ≤ ((s*h : ℕ) : ℤ)*s := seed_weight chart s
  have hts : 4*t ≤ s := (Nat.le_add_right _ _).trans cut.enough
  have hb : 0 ≤ b := by unfold b; omega
  rw [mul_assoc] at mid
  exact finish_seed result hp (by change weight A f ≤ _; omega)

#print axioms insertion_room
#print axioms seed_weight
#print axioms refined

end Arxiv.«2612.03591».Threshold
