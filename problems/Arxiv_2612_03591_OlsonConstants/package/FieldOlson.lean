/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Partial
public import PolynomialBound

/-!
# Olson bounds for a finite field, with an optional factor of order two

These are unconditional theorems for the two groups, with no lower cutoff
for the field size beyond characteristic different from two.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Finset

variable {K ι : Type*} [Field K]

private theorem separate_row (h2 : (2 : K) ≠ 0) {w : ι → K} {b : ι → ZMod 2}
    (h0 : ∀ i, w i ≠ 0) (hi : ∀ i j, b i = b j → w i = w j → i = j)
    (hf : ∀ T : Finset ι, T.Nonempty → (∑ i ∈ T, b i) = 0 → (∑ i ∈ T, w i) ≠ 0)
    (S : Finset ι) (hc : ∀ i ∈ S, ∀ j ∈ S, b i = b j) :
    Grid.Separated S w := by
  classical
  intro i hsi j hsj
  have he := hc i hsi j hsj
  refine ⟨hi i j he, ?_⟩
  intro hop
  have hij : i ≠ j := by
    rintro rfl
    exact mul_ne_zero h2 (h0 i) (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hop)
  apply hf {i,j} (insert_nonempty _ _)
  · have hv : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [sum_pair hij, he, hv]
  · rw [sum_pair hij]
    exact eq_neg_iff_add_eq_zero.mp hop

private theorem indexed_grid [Fintype ι] [DecidableEq ι] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (w : ι → K) (b : ι → ZMod 2)
    (h0 : ∀ i, w i ≠ 0) (hi : ∀ i j, b i = b j → w i = w j → i = j)
    (parity : Bool) (D : Finset K) (hz : 0 ∉ D)
    (hf : ∀ T : Finset ι, T.Nonempty → (parity = true → (∑ i ∈ T, b i) = 0) →
      (∑ i ∈ T, w i) ∈ D) :
    let A := univ.filter fun i => b i = 0
    A.card * (A.card+1) + Aᶜ.card * (Aᶜ.card+1) ≤
      2 * D.card + 2 * (if parity then Aᶜ.card else 0) := by
  let A := univ.filter fun i => b i = 0
  have hA (i : ι) (hi : i ∈ A) : b i = 0 := (mem_filter.mp hi).2
  have hB (i : ι) (hi : i ∈ Aᶜ) : b i = 1 := by
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact (h (b i)).resolve_left fun he =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i, he⟩)
  have hf' (U : Finset ι) (hne : U.Nonempty) (he : (∑ i ∈ U, b i) = 0) :
      (∑ i ∈ U, w i) ≠ 0 := ne_of_mem_of_not_mem (hf _ hne fun _ => he) hz
  apply Grid.two_rows A w parity D h2
    (separate_row h2 h0 hi hf' A fun i h j hj => (hA i h).trans (hA j hj).symm)
    (separate_row h2 h0 hi hf' Aᶜ fun i h j hj => (hB i h).trans (hB j hj).symm) hz
  intro S hs T ht hev hne
  have hd : Disjoint S T := disjoint_left.mpr fun i hi h => mem_compl.mp (ht h) (hs hi)
  rw [← sum_union hd]
  apply hf _ (hne.elim (fun h => h.mono subset_union_left) (fun h => h.mono subset_union_right))
  intro hp
  rw [sum_union hd, sum_eq_zero (fun i hi => hA i (hs hi)), zero_add]
  rw [sum_congr rfl (fun i hi => hB i (ht hi)), sum_const, nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp (hev hp))


/-- Every set of distinct nonempty sums in an odd-characteristic field
that avoids zero satisfies the triangular lower bound. The field here
need not be finite. -/
theorem field_sum_count (h2 : (2 : K) ≠ 0) {A D : Finset K}
    (hz : 0 ∉ D) (h : ∀ S ⊆ A, S.Nonempty → (∑ i ∈ S, i) ∈ D) :
    A.card * (A.card+1) ≤ 2 * D.card := by
  classical
  have hne (i : A) : i.val ≠ 0 := by
    have hh := h {i.val} (singleton_subset_iff.mpr i.property) (singleton_nonempty _)
    rw [sum_singleton] at hh
    exact ne_of_mem_of_not_mem hh hz
  have hbound := indexed_grid h2 (fun x : A => x.val) (fun _ => 0) hne
    (fun _ _ _ he => Subtype.ext he) false D hz
  have him (T : Finset A) (hne : T.Nonempty) : (∑ i ∈ T, i.val) ∈ D := by
    have hh := h (T.image Subtype.val) (image_subset_iff.mpr fun i _ => i.property)
      (hne.image _)
    rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at hh
    exact hh
  have hh := hbound (fun T ht _ => him T ht)
  simp at hh
  exact le_trans (Nat.le_add_right _ _) hh

variable [Fintype K]

/-- Triangular bound for the additive group of every odd-characteristic finite field. -/
theorem field_triangle (h2 : (2 : K) ≠ 0) {A : Finset K} (ha : IsZeroSumFree A) :
    A.card * (A.card+1) < 2 * Fintype.card K := by
  classical
  have h := field_sum_count (A := A) (D := univ.erase 0) h2 (notMem_erase _ _)
    (fun S hS hs => mem_erase.mpr ⟨ha S hS hs, mem_univ _⟩)
  rw [card_erase_of_mem (mem_univ _), card_univ] at h
  have := Fintype.card_pos (α := K)
  omega

/-- Both target inequalities for this family. -/
theorem both_field (h2 : (2 : K) ≠ 0) :
    (∀ A : Finset K, Real.sqrt (2 * Fintype.card K) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant K ≤ olsonConstant (ZMod (Fintype.card K)) := by
  constructor
  · intro A hA hf
    have ht := field_triangle h2 hf
    have hs : A.card * A.card < 2 * Fintype.card K := by nlinarith
    have hr : (A.card : ℝ) * A.card < 2 * (Fintype.card K : ℝ) := by exact_mod_cast hs
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) * Fintype.card K by positivity),
      Real.sqrt_nonneg ((2 : ℝ) * Fintype.card K)]
  · refine Nat.sInf_le fun A he hf => ?_
    exact (cyclic_lower (field_triangle h2 hf)).ne he

/-- Apply the two rows to a product set, assuming it does not contain
the special element with second coordinate zero. -/
private theorem product_grid (h2 : (2 : K) ≠ 0) (A : Finset (ZMod 2 × K))
    (parity : Bool) (h0 : ∀ x ∈ A, x.2 ≠ 0)
    (hf : ∀ S ⊆ A, S.Nonempty → (parity = true → (∑ x ∈ S, x.1) = 0) →
      (∑ x ∈ S, x.2) ≠ 0) :
    ∃ a b : ℕ, a+b = A.card ∧
      a * (a+1) + b * (b+1) ≤ 2 * (Fintype.card K - 1) + 2 * (if parity then b else 0) := by
  classical
  let D := (univ : Finset K).erase 0
  let w := fun x : A => x.val.2
  let t := fun x : A => x.val.1
  have hw (x : A) : w x ≠ 0 := h0 x.val x.property
  have hb := indexed_grid h2 w t hw
    (fun _ _ he₁ he₂ => Subtype.ext (Prod.ext he₁ he₂)) parity D (notMem_erase _ _)
  have hl (T : Finset A) (hne : T.Nonempty)
      (ht : parity = true → (∑ i ∈ T, t i) = 0) : (∑ i ∈ T, w i) ∈ D := by
    have hh := hf (T.image Subtype.val) (image_subset_iff.mpr fun i _ => i.property)
      (hne.image _)
    rw [sum_image (fun _ _ _ _ he => Subtype.ext he),
      sum_image (fun _ _ _ _ he => Subtype.ext he)] at hh
    exact mem_erase.mpr ⟨hh ht,mem_univ _⟩
  let S := univ.filter fun i => t i = 0
  refine ⟨S.card, Sᶜ.card, ?_, ?_⟩
  · simp
  · have hc : D.card = Fintype.card K - 1 := by
      rw [show D = univ.erase 0 from rfl, card_erase_of_mem (mem_univ _), card_univ]
    rw [← hc]
    exact hb hl


/-- Free sets in the binary product with a finite field of odd characteristic. -/
theorem binary_field_square (h2 : (2 : K) ≠ 0)
    {A : Finset (ZMod 2 × K)} (hf : IsZeroSumFree A) :
    A.card * A.card < 4 * Fintype.card K := by
  classical
  let e : ZMod 2 × K := (1,0)
  have nz (x : ZMod 2 × K) (hx : x ∈ A) (hne : x ≠ e) : x.2 ≠ 0 := by
    intro hz
    have hv : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hv x.1 with h | h
    · exact not_isZeroSumFree_of_zero_mem
        (show (0 : ZMod 2 × K) ∈ A by rw [← show x = 0 from Prod.ext h hz]; exact hx) hf
    · exact hne (Prod.ext h hz)
  have hq := Fintype.card_pos (α := K)
  by_cases he : e ∈ A
  · let B := A.erase e
    have hz (x) (hx : x ∈ B) : x.2 ≠ 0 :=
      nz x (mem_erase.mp hx).2 (mem_erase.mp hx).1
    have hproj (S : Finset (ZMod 2 × K)) (hs : S ⊆ B) (hne : S.Nonempty)
        (_ : false = true → (∑ x ∈ S, x.1) = 0) : (∑ x ∈ S, x.2) ≠ 0 := by
      intro ht
      have h0 : (∑ x ∈ S, x).2 = 0 :=
        (map_sum (AddMonoidHom.snd (ZMod 2) K) (fun x => x) S).trans ht
      have hv : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      have hsa : S ⊆ A := hs.trans (erase_subset _ _)
      rcases hv (∑ x ∈ S, x).1 with h | h
      · exact hf S hsa hne (Prod.ext h h0)
      · have heS : e ∉ S := fun hin => notMem_erase _ _ (hs hin)
        apply hf (insert e S) (insert_subset he hsa) (insert_nonempty _ _)
        rw [sum_insert heS, show (∑ x ∈ S, x) = e from Prod.ext h h0]
        exact Prod.ext (show (1 : ZMod 2)+1=0 by decide) (zero_add (0 : K))
    obtain ⟨a,b,hsum,hle⟩ := product_grid h2 B false hz hproj
    have hc : B.card + 1 = A.card := card_erase_add_one he
    simp at hle
    rw [← hc, ← hsum]
    have hu : (Fintype.card K - 1) + 1 = Fintype.card K := by omega
    nlinarith [two_mul_le_add_sq a b]
  · have hz (x) (hx : x ∈ A) : x.2 ≠ 0 := nz x hx (ne_of_mem_of_not_mem hx he)
    have hproj (S : Finset (ZMod 2 × K)) (hs : S ⊆ A) (hne : S.Nonempty)
        (hp : true = true → (∑ x ∈ S, x.1) = 0) : (∑ x ∈ S, x.2) ≠ 0 := by
      intro ht
      exact hf S hs hne (Prod.ext
        ((map_sum (AddMonoidHom.fst (ZMod 2) K) (fun x => x) S).trans (hp rfl))
        ((map_sum (AddMonoidHom.snd (ZMod 2) K) (fun x => x) S).trans ht))
    obtain ⟨a,b,hsum,hle⟩ := product_grid h2 A true hz hproj
    simp only [↓reduceIte] at hle
    rw [← hsum]
    have hu : (Fintype.card K - 1) + 1 = Fintype.card K := by omega
    nlinarith [two_mul_le_add_sq (a+1) b]

theorem both_binary_field (h2 : (2 : K) ≠ 0) :
    (∀ A : Finset (ZMod 2 × K), Real.sqrt (2 * Fintype.card (ZMod 2 × K)) ≤ A.card →
      ¬ IsZeroSumFree A) ∧
    olsonConstant (ZMod 2 × K) ≤ olsonConstant (ZMod (Fintype.card (ZMod 2 × K))) := by
  have he : Even (Fintype.card (ZMod 2 × K)) := by
    rw [Fintype.card_prod, ZMod.card, two_mul]
    exact ⟨_,rfl⟩
  suffices her : ∀ A : Finset (ZMod 2 × K),
      Real.sqrt (2 * Fintype.card (ZMod 2 × K)) ≤ A.card → ¬ IsZeroSumFree A from
    ⟨her,subocz_of_erdos_even he her⟩
  intro A h hf
  have hnat : A.card * A.card < 2 * Fintype.card (ZMod 2 × K) := by
    rw [Fintype.card_prod, ZMod.card]
    nlinarith [binary_field_square h2 hf]
  have hr : (A.card : ℝ)*A.card < 2*(Fintype.card (ZMod 2 × K) : ℝ) := by
    exact_mod_cast hnat
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) * Fintype.card (ZMod 2 × K) by positivity),
    Real.sqrt_nonneg ((2 : ℝ) * Fintype.card (ZMod 2 × K))]

#print axioms separate_row
#print axioms indexed_grid
#print axioms field_sum_count
#print axioms field_triangle
#print axioms both_field
#print axioms product_grid
#print axioms binary_field_square
#print axioms both_binary_field

end Arxiv.«2612.03591».Bounds
