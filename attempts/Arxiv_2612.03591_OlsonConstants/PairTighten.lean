/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FlexibleCuts

/-!
# Tightening with two disjoint bands and a variable omission count
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A B : Finset G} {f : G → G × ℤ} {i : G}
  {m h a u z s t r R j P J : ℕ} {q : ℕ} {p : G →+ ZMod q}

theorem pair_insert (nn : ∀ i ∈ A, 0 ≤ (f i).2)
    (test : pairedTest m h a r J u z t s = true) (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J)
    (chart : Chart A f h R P j) (dense : Dense A f h (u+(R-r)) z) (sb : band A f 0 s ⊆ B) (ba : B ⊆ A)
    (next : Next A B f i) :
    (f i).2 ≤ 2*(s : ℤ)+1-2*t + (weight B f - weight (band A f 0 s) f) - (2*t+1) + 1 := by
  simp only [pairedTest,decide_eq_true_eq] at test
  obtain ⟨_,choice,_,many,_,space⟩ := test
  let d := ht f i
  let w := (added B f (band A f 0 s)).card
  have cost : (s+1 : ℤ)*w ≤ weight B f - weight (band A f 0 s) f := added_cost nn sb ba
  have inc : (w : ℤ) ≤ weight B f - weight (band A f 0 s) f := by nlinarith
  have hi : (f i).2 ≤ d := by unfold d ht; omega
  have hts : 4*t ≤ s := (Nat.le_add_right _ _).trans choice
  by_cases now : d ≤ s
  · omega
  by_cases tall : d ≤ u+(R-r)
  · have before : (d-1)*h ≤ s*h+w+z := slice_before next chart dense
      (show d-1 ≤ u+(R-r) by omega) (show d-1 < d by omega) s
    have := price_overflow pos choice before
    omega
  have count := slice_before next chart dense le_rfl (show u+(R-r) < d by omega) s
  have hu := moved_pair pos low fit many space count (show d ≤ R+j from chart_bound chart i next.1)
  have hl : (d : ℤ)+4*t ≤ (s+1 : ℤ)*w+2*s+1 := by exact_mod_cast hu
  omega

theorem pair_tighten [Fintype G] (onto : Function.Surjective p)
    (hk : h = Nat.card p.ker) (cap : 2*a ≤ h) (bound : zeros A f ≤ a) (le : m ≤ A.card)
    (ha : IsZeroSumFree A) (align : Oriented A p f)
    (test : pairedTest m h a r J u z t s = true) (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J)
    (chart : Chart A f h R P j) (dense : Dense A f h (u+(R-r)) z) :
    Covers p A f (2*t+1) (weight A f-(2*t+1)) := by
  have pass := test
  simp only [pairedTest,decide_eq_true_eq] at pass
  obtain ⟨slots,choice,upto,_,start,_⟩ := pass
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
    cross_tight chart dense hk onto hp inj (by omega) slots
  let H := fun B => Covers p B f l (b+(weight B f-weight S f))
  have init : H S := by simpa [H] using seed
  have result : H A := by
    apply restore_ordered (f := f) H (filter_subset _ _) init
    intro D hs hd old i next
    have gap := pair_insert nn' test pos low fit chart dense hs hd next
    have new := Coverage.extend old next.2.1 (hp i next.1) gap
    unfold H
    rw [weight_insert next.2.1,add_sub_right_comm,← add_assoc]
    exact new
  have cheap : Cheap A.card h (zeros A f) (weight A f) := by
    rw [chart_weight nn' chart]
    have := chart.cheap
    unfold Cheap at this ⊢
    nlinarith
  have mid := price_middle pos start le cap bound cheap
  have hs : weight S f ≤ ((s*h : ℕ) : ℤ)*s := seed_weight chart s
  have hts : 4*t ≤ s := (Nat.le_add_right _ _).trans choice
  have hb : 0 ≤ b := by unfold b; omega
  rw [mul_assoc] at mid
  exact finish_seed result hp (by change weight A f ≤ _; omega)

#print axioms pair_insert
#print axioms pair_tighten

end Arxiv.«2612.03591».Threshold
