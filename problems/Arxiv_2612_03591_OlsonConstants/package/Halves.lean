/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rectangle

/-!
# Cutting a row interval at the first sufficient surplus
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [DecidableEq G] {D : Finset G} {t L h k : ℕ} {v : G → ℕ}

def firstPart (D : Finset G) (v : G → ℕ) (s : ℕ) := D.filter (fun i => v i ≤ s)

omit [DecidableEq G] in
theorem first_part_inc (bound : ∀ j, (D.filter (fun i => v i = j)).card ≤ h) (s : ℕ) :
    (firstPart D v (s+1)).card ≤ (firstPart D v s).card+h := by
  change Packing.low D v (s+1) ≤ Packing.low D v s+h
  rw [Packing.step]
  exact Nat.add_le_add_left (bound (s+1)) _

theorem split_cut (rangev : ∀ i ∈ D, t ≤ v i ∧ v i ≤ L)
    (bound : ∀ j, (D.filter (fun i => v i = j)).card ≤ h)
    (ht : 1 ≤ t) (le : t ≤ L) (hk : 1 ≤ k)
    (surplus : (L+2)*h+2*k ≤ 2*D.card+t*h+1) :
    ∃ s, t ≤ s ∧ s ≤ L ∧
      (s+1-t)*h+k ≤ 2*(firstPart D v s).card ∧
      (L-s)*h+k ≤ 2*(D \ firstPart D v s).card := by
  have full : firstPart D v L = D := filter_true_of_mem (fun i hi => (rangev i hi).2)
  let Good := fun s : ℕ => t ≤ s ∧ (s+1)*h+k ≤ 2*(firstPart D v s).card+t*h
  have ex : ∃ s : ℕ, Good s := ⟨L,le,by rw [full]; nlinarith⟩
  let s := Nat.find ex
  have proof : Good s := Nat.find_spec ex
  obtain ⟨small,main⟩ := proof
  have below : s ≤ L := Nat.find_min' ex ⟨le,by rw [full]; nlinarith⟩
  have prev : 2*(firstPart D v (s-1)).card+t*h < s*h+k := by
    by_cases eq : s = t
    · have none : firstPart D v (s-1) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro i hi
        have := rangev i hi
        omega
      rw [none,card_empty,eq]
      omega
    have hu : ¬ Good (s-1) := Nat.find_min ex (show s-1 < s by omega)
    have := not_and.mp hu (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s),not_le] at this
  have step := first_part_inc bound (s-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at step
  have sub : firstPart D v s ⊆ D := filter_subset _ _
  have rem := card_sdiff_add_card_eq_card sub
  have he := Nat.mul_le_mul_right h (show t ≤ s+1 by omega)
  have hg := Nat.mul_le_mul_right h (show s ≤ L from below)
  refine ⟨s,small,below,?_,?_⟩
  · rw [Nat.sub_mul]; omega
  · rw [Nat.sub_mul]
    rw [add_mul] at surplus
    omega

theorem surplus_cut (rangev : ∀ i ∈ D, t ≤ v i ∧ v i ≤ L)
    (bound : ∀ j, (D.filter (fun i => v i = j)).card ≤ h)
    (ht : 1 ≤ t) (le : t ≤ L)
    (surplus : L*h+4*h+7 ≤ 2*D.card) :
    ∃ s, t ≤ s ∧ s ≤ L ∧
      (s+1-t+t/2+1)*h+4 ≤ 2*(firstPart D v s).card ∧
      (L-s+t/2+1)*h+4 ≤ 2*(D \ firstPart D v s).card := by
  have lt := Nat.mul_le_mul_right h (show 2*(t/2) ≤ t by omega)
  obtain ⟨s,lo,hi,first,second⟩ := split_cut rangev bound ht le
    (show 1 ≤ (t/2+1)*h+4 by omega) (by nlinarith)
  exact ⟨s,lo,hi,by nlinarith,by nlinarith⟩

#print axioms first_part_inc
#print axioms split_cut
#print axioms surplus_cut

end Arxiv.«2612.03591».Threshold
