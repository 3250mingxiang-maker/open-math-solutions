/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import BandPlan
public import SparePairs

/-!
# Using the paired bands to cover the full middle of the interval
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A B : Finset G} {f : G → G × ℤ} {i : G}
  {h u s t R P J : ℕ} {q : ℕ} {p : G →+ ZMod q}

omit [AddCommGroup G] in
theorem slice_before {z v : ℕ} (next : Next A B f i)
    (chart : Chart A f h R P J) (dense : Dense A f h u z) (time : v ≤ u)
    (lt : v < ht f i) (s : ℕ) :
    v*h ≤ s*h + (added B f (band A f 0 s)).card+z := by
  have h₁ := preceding (S := band A f 0 s) next lt
  have h₂ := chart_upto chart dense time
  have h₃ := band_upper chart s
  omega

theorem slice_insert (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (cut : Slicer A.card h u s t) (chart : Chart A f h R P J) (dense : Dense A f h u 10)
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
  · have before : (d-1)*h ≤ s*h+w+10 := slice_before next chart dense
      (show d-1 ≤ u by omega) (show d-1 < d by omega) s
    have := slicer_overflow cut (by omega : s < d) before
    omega
  have count := slice_before next chart dense le_rfl (show u < d by omega) s
  have hu : d ≤ (s+1)*w := (chart_bound chart i next.1).trans (slicer_space cut maxi count)
  have hl : (d : ℤ) ≤ (s+1 : ℤ)*w := by exact_mod_cast hu
  omega

theorem slice_cover [Fintype G] (onto : Function.Surjective p)
    (hk : h = Nat.card p.ker) (cap : 2*zeros A f ≤ h)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (cut : Slicer A.card h u s t) (chart : Chart A f h R P J) (dense : Dense A f h u 10)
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
    cross_tight chart dense hk onto hp inj cut.reach cut.lower
  let H := fun B => Covers p B f l (b+(weight B f-weight S f))
  have init : H S := by simpa [H] using seed
  have result : H A := by
    apply restore_ordered (f := f) H (filter_subset _ _) init
    intro D hs hd old i next
    have gap := slice_insert nn' cut chart dense maxi hs hd next
    have new := Coverage.extend old next.2.1 (hp i next.1) gap
    unfold H
    rw [weight_insert next.2.1,add_sub_right_comm,← add_assoc]
    exact new
  have cheap : Cheap A.card h (zeros A f) (weight A f) := by
    rw [chart_weight nn' chart]
    have := chart.cheap
    unfold Cheap at this ⊢
    nlinarith
  have mid := slicer_mid cut cap cheap
  have hs : weight S f ≤ ((s*h : ℕ) : ℤ)*s := seed_weight chart s
  have hts : 4*t ≤ s := (Nat.le_add_right _ _).trans cut.enough
  have hb : 0 ≤ b := by unfold b; omega
  rw [mul_assoc] at mid
  exact finish_seed result hp (by change weight A f ≤ _; omega)

#print axioms slice_before
#print axioms slice_insert
#print axioms slice_cover

end Arxiv.«2612.03591».Threshold
