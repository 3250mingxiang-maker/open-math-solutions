/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Reference

/-!
# Counting positions in consecutive bands of heights
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage Packing

variable {G : Type} {A : Finset G} {f : G → G × ℤ}
  {z R P J h u r t : ℕ}

/-- There are at most z blank slots among all the positive heights up to u. -/
def Dense (A : Finset G) (f : G → G × ℤ) (h u z : ℕ) : Prop :=
  u*h ≤ low (exterior A f) (ht f) u + z

def band (A : Finset G) (f : G → G × ℤ) (r t : ℕ) : Finset G :=
  A.filter (fun i => r < ht f i ∧ ht f i ≤ r+t)

theorem chart_dense (chart : Chart A f h R P J) (lt : u < R) (le : J/(R-u) ≤ z) :
    Dense A f h u z := by
  have h := omissions chart.positive chart.cap chart.pack chart.total.le lt
  unfold Dense
  omega

theorem chart_bound (chart : Chart A f h R P J) (i : G) (hi : i ∈ A) :
    ht f i ≤ R+J := by
  by_cases h : 0 < (f i).2
  · exact height_bound chart.positive chart.cap chart.pack chart.total.le (mem_filter.mpr ⟨hi,h⟩)
  unfold ht
  omega

theorem chart_upto (chart : Chart A f h R P J) (dense : Dense A f h u z)
    {v : ℕ} (lt : v ≤ u) : v*h ≤ low (exterior A f) (ht f) v + z := by
  have hl := initial_capacity chart.positive chart.cap v
  have deficit := slot_deficit chart.cap (M := v)
    (z := v*h-low (exterior A f) (ht f) v) (by omega) u lt
  unfold Dense at dense
  omega

theorem low_decomposition (A : Finset G) (f : G → G × ℤ) (r t : ℕ) :
    low (exterior A f) (ht f) (r+t) = low (exterior A f) (ht f) r + (band A f r t).card := by
  classical
  let T := fun v => (exterior A f).filter (fun i => ht f i ≤ v)
  have hm : T r ⊆ T (r+t) := by
    intro i hi
    obtain ⟨ha,hv⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha,by omega⟩
  have he : T (r+t) \ T r = band A f r t := by
    ext i
    simp only [T,band,mem_sdiff,exterior,ht]
    by_cases e : i ∈ A <;> simp [e]
    omega
  change (T (r+t)).card = (T r).card+_
  rw [← he,add_comm (T r).card,card_sdiff_add_card_eq_card hm]

theorem band_count (chart : Chart A f h R P J) (dense : Dense A f h u z)
    (lt : r+t ≤ u) : t*h ≤ (band A f r t).card + z := by
  have slot := chart_upto chart dense lt
  rw [low_decomposition,add_mul] at slot
  have := initial_capacity chart.positive chart.cap r
  omega

theorem band_upper (chart : Chart A f h R P J) (t : ℕ) :
    (band A f 0 t).card ≤ t*h := by
  have := initial_capacity chart.positive chart.cap (0+t)
  rw [low_decomposition,zero_add] at this
  omega

theorem band_bounds {i : G} (hi : i ∈ band A f r t) :
    i ∈ A ∧ (r : ℤ) < (f i).2 ∧ (f i).2 ≤ (r : ℤ)+t := by
  obtain ⟨ha,lo,up⟩ := mem_filter.mp hi
  unfold ht at *
  exact ⟨ha,by omega,by omega⟩

#print axioms chart_dense
#print axioms chart_bound
#print axioms chart_upto
#print axioms low_decomposition
#print axioms band_count
#print axioms band_upper
#print axioms band_bounds

end Arxiv.«2612.03591».Threshold
