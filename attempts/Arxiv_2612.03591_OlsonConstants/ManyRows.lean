/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PolynomialBound

/-!
# A signed grid with an arbitrary finite set of rows

The auxiliary polynomial F is left as a parameter. Later it will be a
character sum detecting which negative selections project to zero.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Grid

open Finset MvPolynomial

variable {ι K R : Type*} [Fintype ι] [Fintype R] [Field K]
  [DecidableEq R] [DecidableEq ι] [DecidableEq K]

omit [Fintype R] [DecidableEq ι] in
def row (b : ι → R) (x : R) := univ.filter (fun i => b i = x)

omit [DecidableEq ι] in
theorem sum_rows {M : Type*} [AddCommMonoid M] (b : ι → R) (f : ι → M) :
    ∑ x, ∑ i ∈ row b x, f i = ∑ i, f i := by
  simp only [row, sum_filter]
  rw [sum_comm]
  simp

omit [DecidableEq ι] in
theorem card_rows (b : ι → R) :
    ∑ x, (row b x).card = Fintype.card ι := by
  simpa using sum_rows b (fun _ => (1 : ℕ))

/-- The degree cost of a polynomial which is nonzero at the positive point
and kills all nonempty sign choices of total field weight zero. -/
theorem many_rows (b : ι → R) (w : ι → K) (F : MvPolynomial ι K)
    (D : Finset K) (h2 : (2 : K) ≠ 0) (hs : ∀ x, Separated (row b x) w)
    (hz : 0 ∉ D) (hF : eval w F ≠ 0)
    (ht : ∀ (T : R → Finset ι), (∀ x, T x ⊆ row b x) → (∃ x, (T x).Nonempty) →
      ∀ y : ι → K, (∀ x, (∏ i ∈ row b x, y i) =
        (-1 : K)^(T x).card * ∏ i ∈ row b x, w i) →
        (∑ i, y i) + 2*(∑ x, ∑ i ∈ T x, w i) = ∑ i, w i → eval y F ≠ 0 →
        (∑ x, ∑ i ∈ T x, w i) ∈ D) :
    ∑ x, (row b x).card * ((row b x).card+1) ≤ 2 * D.card + 2 * F.totalDegree := by
  let r : ι → ℕ := fun i => (Fintype.equivFin ι i).val
  have hr : Function.Injective r := fun _ _ h =>
    (Fintype.equivFin ι).injective (Fin.ext h)
  let L (i : ι) := side (row b (b i)) r w i
  have hl (x : R) (i : ι) (hi : i ∈ row b x) : L i = side (row b x) r w i := by
    unfold L
    rw [(mem_filter.mp hi).2]
  let H : MvPolynomial ι K := ∏ x, collision (row b x) r
  let G := H * F * testSums w D
  have hG : eval w G ≠ 0 := by
    simp only [G, map_mul, H, map_prod]
    exact mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr (fun x _ =>
      collision_nonzero r (hs x))) hF) (testSums_mark h2 hz)
  have hu (y : ι → K) (hy : ∀ i, y i ∈ L i) (hg : eval y G ≠ 0) : y = w := by
    simp only [G, map_mul, H, map_prod, ne_eq, mul_eq_zero, not_or, prod_ne_zero_iff] at hg
    have hc (x : R) : eval y (collision (row b x) r) ≠ 0 := hg.1.1 x (mem_univ _)
    choose T hT hsums hprods hmark using (fun x : R =>
      decode_row (w := w) (y := y) (S := row b x) hr
        (fun i hi => hl x i hi ▸ hy i) (hc x))
    have hempty (x : R) : T x = ∅ := by
      by_contra hn
      have he : (∑ i, y i) + 2*(∑ x, ∑ i ∈ T x, w i) = ∑ i, w i := by
        rw [← sum_rows b y, ← sum_rows b w, Finset.mul_sum, ← sum_add_distrib]
        exact sum_congr rfl (fun i _ => hsums i)
      have hmem := ht T hT ⟨x, nonempty_iff_ne_empty.mpr hn⟩ y hprods he hg.1.2
      exact hg.2 (testSums_vanish hmem he)
    funext i
    exact hmark (b i) (hempty _) i (mem_filter.mpr ⟨mem_univ i,rfl⟩)
  have hmain := unique_degree L w (fun i => mark_mem _ _ _ _) G hG hu
  have hdegH : H.totalDegree ≤ 2 * ∑ x, pairs (row b x) r := by
    unfold H
    apply (totalDegree_finsetProd _ _).trans
    rw [Finset.mul_sum]
    exact sum_le_sum fun _ _ => collision_degree _ _
  have hdeg : G.totalDegree ≤ 2 * (∑ x, pairs (row b x) r) + F.totalDegree + D.card :=
    (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add hdegH le_rfl)) (testSums_degree _ _))
  have hlen (x : R) :
      2 * (∑ i ∈ row b x, ((L i).card-1)) =
        (row b x).card * ((row b x).card+1) + 4*pairs (row b x) r := by
    rw [sum_congr rfl (fun i hi => congrArg (fun s : Finset K => s.card-1) (hl x i hi))]
    exact side_total hr (hs x)
  have hsides := sum_congr (s₁ := univ) rfl (fun x _ => hlen x)
  rw [← Finset.mul_sum, sum_rows b, sum_add_distrib, ← Finset.mul_sum] at hsides
  omega

#print axioms sum_rows
#print axioms card_rows
#print axioms many_rows

end Arxiv.«2612.03591».Grid
