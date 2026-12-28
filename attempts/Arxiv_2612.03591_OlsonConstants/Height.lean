/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Support

/-!
A lift by nonnegative heights has at most one kernel's worth of points at
each height. We do not require the heights to be smaller than the quotient
order, or the group extension to split.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Support

open Finset

variable {G Q ι : Type*} [AddCommGroup G] [AddCommGroup Q]
variable [Fintype G] [DecidableEq Q] [DecidableEq G]

omit [DecidableEq G] in
/-- Translation by any point of the fibre injects the fibre into the kernel. -/
theorem fibre_le_kernel (p : G →+ Q) (X : Finset G) (z : Q) :
    (X.filter fun x => p x = z).card ≤ Fintype.card p.ker := by
  by_cases ht : (X.filter fun x => p x = z).Nonempty
  · obtain ⟨a,ha⟩ := ht
    let K := univ.filter fun x : G => p x = 0
    have hk : K.card = Fintype.card p.ker := by
      change (univ.filter fun x : G => p x = 0).card = _
      rw [← Fintype.card_subtype]
      rfl
    rw [← hk]
    apply card_le_card_of_injOn (fun x => x-a)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,(mem_filter.mp hx).2,
        (mem_filter.mp ha).2,sub_self]⟩
    · intro x _ y _ he
      exact sub_left_inj.mp he
  · simp [not_nonempty_iff_eq_empty.mp ht]

/-- Count integer layers before reduction, even if some reduce to the same residue. -/
theorem support_layers (p : G →+ Q) (q : Q) {A : Finset ι}
    {w : ι → G} {f : ι → ℕ} (hp : ∀ i ∈ A, p (w i) = f i • q) :
    (sums A w).card ≤ Fintype.card p.ker * ((∑ i ∈ A, f i)+1) := by
  let I := range ((∑ i ∈ A, f i)+1)
  let Y := I.image (fun n : ℕ => n • q)
  have hv : ∀ x ∈ sums A w, p x ∈ Y := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_sums.mp hx
    have hn : (∑ i ∈ T, f i) ≤ ∑ i ∈ A, f i := sum_le_sum_of_subset ht
    refine mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hn),?_⟩
    rw [map_sum, sum_smul]
    exact sum_congr rfl (fun i hi => (hp i (ht hi)).symm)
  have hc := card_le_mul_card_image_of_maps_to hv (Fintype.card p.ker)
    (fun z _ => fibre_le_kernel p (sums A w) z)
  have hy : Y.card ≤ I.card := card_image_le
  exact hc.trans (Nat.mul_le_mul_left _ (hy.trans (card_range _).le))

variable [DecidableEq ι]

/-- A lower bound on the support after one deletion gives a necessary
inequality for the original weight and the height of the deleted term. -/
theorem retained_height (p : G →+ Q) (q : Q) {A : Finset ι}
    {w : ι → G} {f : ι → ℕ} (hp : ∀ i ∈ A, p (w i) = f i • q)
    {j : ι} (hj : j ∈ A) {U s : ℕ}
    (hs : U < (sums (A.erase j) w).card + s) :
    U + Fintype.card p.ker * f j <
      Fintype.card p.ker * ((∑ i ∈ A, f i)+1) + s := by
  have he := support_layers p q (A := A.erase j) (w := w) (f := f)
    (fun i hi => hp i (mem_of_mem_erase hi))
  rw [← sum_erase_add _ _ hj,add_right_comm (∑ i ∈ A.erase j, f i),Nat.mul_add]
  omega

#print axioms fibre_le_kernel
#print axioms support_layers
#print axioms retained_height

end Arxiv.«2612.03591».Support
