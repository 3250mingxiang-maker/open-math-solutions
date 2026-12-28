/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import History

/-!
# Initial deletions selected by the total sum

An independent collection of directions together with the total sum gives
a bound on the support of what remains. The directions need not be distinct
from the total sum for the disjointness and counting identities themselves.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Support

open Finset

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]
variable {A B T : Finset ι} {w : ι → G}

def cube (s : G) (T : Finset ι) (w : ι → G) : Finset G :=
  sums T w ∪ shift (sums T w) s

theorem mem_cube {s x : G} :
    x ∈ cube s T w ↔ x ∈ sums T w ∨ x-s ∈ sums T w := by
  rw [cube, mem_union, mem_shift]

theorem cube_empty {s : G} (hs : s ≠ 0) (w : ι → G) :
    (cube s ∅ w).card = 2 := by
  have he : cube s ∅ w = {s,0} := by
    ext x
    simp [mem_cube,mem_sums]
    rw [show 0 = x ↔ x = 0 from eq_comm,show 0 = x - s ↔ x - s = 0 from eq_comm,
      sub_eq_zero,or_comm]
  simp [he,hs]

variable [DecidableEq ι]

theorem sums_insert {j : ι} (hj : j ∉ T) (w : ι → G) :
    sums (insert j T) w = sums T w ∪ shift (sums T w) (w j) := by
  ext x
  rw [mem_union,mem_shift,mem_sums]
  constructor
  · rintro ⟨S,hS,rfl⟩
    by_cases h : j ∈ S
    · right
      refine mem_sums.mpr ⟨S.erase j,?_,sum_erase_eq_sub h⟩
      intro i hi
      obtain ⟨hne,hin⟩ := mem_erase.mp hi
      exact (mem_insert.mp (hS hin)).resolve_left hne
    · left
      exact mem_sums.mpr ⟨S,fun i hi =>
        (mem_insert.mp (hS hi)).resolve_left (by rintro rfl; exact h hi),rfl⟩
  · rintro (h|h)
    · obtain ⟨S,hS,rfl⟩ := mem_sums.mp h
      exact ⟨S,hS.trans (subset_insert _ _),rfl⟩
    · obtain ⟨S,hS,hs⟩ := mem_sums.mp h
      exact ⟨insert j S,insert_subset_insert j hS,by
        rw [sum_insert (fun h => hj (hS h)),hs]
        abel⟩

theorem cube_insert {j : ι} (hj : j ∉ T) (w : ι → G) (s : G) :
    cube s (insert j T) w = cube s T w ∪ shift (cube s T w) (w j) := by
  ext x
  simp only [mem_cube,sums_insert hj,mem_union,mem_shift]
  rw [show x - s - w j = x - w j - s by abel]
  tauto

theorem cube_count {j : ι} (hj : j ∉ T) (w : ι → G) (s : G) :
    (cube s (insert j T) w).card +
      (cube s T w ∩ shift (cube s T w) (w j)).card = 2 * (cube s T w).card := by
  rw [cube_insert hj,card_union_add_card_inter,shift_card,two_mul]

theorem cube_upper {s : G} (hs : s ≠ 0) (T : Finset ι) (w : ι → G) :
    (cube s T w).card ≤ 2 ^ (T.card + 1) := by
  induction T using Finset.induction_on with
  | empty => simp [cube_empty hs]
  | @insert j T hj ih =>
    have h := cube_count hj w s
    rw [card_insert_of_notMem hj, pow_succ]
    omega

/-- Distinct sums of the full cube give distinct sums at every previous step. -/
theorem cube_prefix {s : G} (hs : s ≠ 0)
    (hmax : (cube s T w).card = 2 ^ (T.card + 1)) {P : Finset ι} (hp : P ⊆ T) :
    (cube s P w).card = 2 ^ (P.card + 1) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T ⊆ P
    · rwa [Subset.antisymm hp h]
    obtain ⟨j,hj,hjp⟩ := not_subset.mp h
    have he : insert j (T.erase j) = T := insert_erase hj
    have hstep := cube_count (notMem_erase j T) w s
    have hsize := card_insert_of_notMem (notMem_erase j T)
    rw [he] at hsize hstep
    rw [hsize,pow_succ] at hmax
    have hbound := cube_upper hs (T.erase j) w
    refine ih (T.erase j) (erase_ssubset hj) (by omega) ?_
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; exact hjp hx,hp hx⟩

/-- Reverse the proper support around the full sum. All sums of the removed
terms, with or without that full sum, must miss this reflected support. -/
theorem cube_disjoint (ha : FreeWeights A w) (hb : B ⊆ A) :
    Disjoint (cube (∑ i ∈ A, w i) (A \ B) w)
      ((core B w).image (fun z => (∑ i ∈ A, w i) - z)) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
  rcases mem_cube.mp hx with h|h
  · have hfull : (∑ i ∈ A, w i) ∈ core A w :=
      core_translate ha hb h (mem_image.mpr ⟨z,hz,by abel⟩)
    exact (mem_sdiff.mp hfull).2 (mem_insert_of_mem (mem_singleton_self _))
  · have hzero : 0 ∈ core A w :=
      core_translate ha hb h (mem_image.mpr ⟨z,hz,by abel⟩)
    exact (mem_sdiff.mp hzero).2 (mem_insert_self _ _)

theorem cube_limit [Fintype G] (ha : FreeWeights A w) (hb : B ⊆ A)
    (hne : B.Nonempty) :
    (sums B w).card + (cube (∑ i ∈ A, w i) (A \ B) w).card ≤ Fintype.card G + 2 := by
  have hp : Function.Injective (fun z => (∑ i ∈ A, w i) - z) := by
    intro x y h
    simpa using h
  have h := card_le_univ (cube (∑ i ∈ A, w i) (A \ B) w ∪
    (core B w).image (fun z => (∑ i ∈ A, w i) - z))
  rw [card_union_of_disjoint (cube_disjoint ha hb),card_image_of_injective _ hp] at h
  have hf : FreeWeights B w := fun S hs => ha S (hs.trans hb)
  have hcard := core_card hf hne
  omega

#print axioms mem_cube
#print axioms cube_empty
#print axioms sums_insert
#print axioms cube_insert
#print axioms cube_count
#print axioms cube_upper
#print axioms cube_prefix
#print axioms cube_disjoint
#print axioms cube_limit

end Arxiv.«2612.03591».Support
