import FormalConjecturesUtil

/-! Rank-one updates and the passage from an invariant subspace to the
    whole space in the Round 3 linear-group arguments. -/
namespace Kourovka.«19.12»

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def kick (u : V) (f : V →ₗ[K] K) (v : V) : V := v + f v • u

/-- H = 1 + u f, r = 1 + f u. -/
theorem kick_inverse (u : V) (f : V →ₗ[K] K) {r : K}
    (hr : r = 1 + f u) (hne : r ≠ 0) (v : V) :
    kick u ((-r⁻¹) • f) (kick u f v) = v ∧ kick u f (kick u ((-r⁻¹) • f) v) = v := by
  have hh : r⁻¹ * r = 1 := inv_mul_cancel₀ hne
  simp only [kick, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul]
  have h₁ : -r⁻¹ * (f v + f v * f u) = -(f v) := by
    rw [show f v + f v * f u = r * f v by rw [hr]; ring]
    rw [← mul_assoc, neg_mul, hh, neg_one_mul]
  have h₂ : f v + -r⁻¹ * f v * f u = -(-r⁻¹ * f v) := by
    linear_combination -(f v) * hh + r⁻¹ * f v * hr
  rw [show -r⁻¹ * f v + f v * (-r⁻¹ * f u) = -r⁻¹ * (f v + f v * f u) by ring,
    h₁, h₂]
  simp

/-- Elementwise matrix identity of §2 in linear_rank_two.md. -/
theorem rank_two_update (x : V ≃ₗ[K] V) (w : V) (f φ : V →ₗ[K] K)
    {r : K} (hr : r = 1 + f (x w)) (hne : r ≠ 0) (v : V) :
    x.symm (kick (x w) ((-r⁻¹) • f) (x (kick w φ (kick (x w) f v)))) =
    kick w (r⁻¹ • (φ - f.comp x.toLinearMap)) (kick (x w) f v) := by
  generalize kick (x w) f v = z
  simp only [kick, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
    LinearEquiv.symm_apply_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, add_assoc, ← add_smul]
  have hh : r⁻¹ * r = 1 := inv_mul_cancel₀ hne
  congr 2
  linear_combination -(φ z) * hh + r⁻¹ * φ z * hr

/-- The two columns of the restriction to the specified plane. -/
theorem moving_columns (w u : V) (g f : V →ₗ[K] K) (r b : K)
    (hr : 1 + f u = r) (hg : 1 + g w = b) :
    kick w g (kick u f w) = (b + g u * f w) • w + f w • u ∧
    kick w g (kick u f u) = (r * g u) • w + r • u := by
  rw [← hr, ← hg]
  simp only [kick, map_add, map_smul, smul_eq_mul, add_smul, one_smul, add_mul,
    one_mul, mul_comm (g u) (f w)]
  constructor <;> abel

end

section
variable {V : Type*}

/-- Agreement of the full and restricted images at the first step
    suffices for equality of the images of every positive iterate. -/
theorem positive_image (N : V → V) (W : Set V) (h : Set.range N ⊆ N '' W)
    (k : ℕ) : Set.range (N^[k+1]) = (N^[k+1]) '' W := by
  apply Set.Subset.antisymm _ (Set.image_subset_range _ _)
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw, he⟩ := h (Set.mem_range_self z)
  refine ⟨w, hw, ?_⟩
  simp only [Function.iterate_succ_apply, he]

end

/-- The height inequalities on neighbouring primary summands. -/
theorem layer_separation {j l : ℕ} (hd : j+2 ≤ l ∨ l+2 ≤ j) :
    (j+1)/2 < (l+1)/2 ∨ l - (l+1)/2 < j - (j+1)/2 := by
  omega

/-- Greedy summand selection with a forbidden set at each step. -/
theorem fresh_summand {ι : Type*} (V U B : Finset ι) (d : ι → ℕ) (r h : ℕ)
    (hd : ∀ i ∈ U, d i ≤ 2*r) (hu : U.card ≤ h-1)
    (hb : ∑ i ∈ B, d i ≤ 6*r^2)
    (hn : 6*r^2 + 2*r*(h-1) < ∑ i ∈ V, d i) :
    ∃ i ∈ V, i ∉ U ∧ i ∉ B := by
  classical
  by_contra! hno
  have hsub : V ⊆ U ∪ B := by
    intro i hi
    by_cases he : i ∈ U
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (hno i hi he)
  have h1 : ∑ i ∈ U, d i ≤ 2*r*(h-1) := by
    calc
      _ ≤ ∑ _i ∈ U, 2*r := Finset.sum_le_sum hd
      _ = 2*r*U.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := d) (fun i _ _ => Nat.zero_le _)
  have h3 : (∑ i ∈ U ∪ B, d i) + (∑ i ∈ U ∩ B, d i) =
      (∑ i ∈ U, d i) + ∑ i ∈ B, d i := Finset.sum_union_inter
  omega

#print axioms kick_inverse
#print axioms rank_two_update
#print axioms moving_columns
#print axioms positive_image
#print axioms layer_separation
#print axioms fresh_summand

end Kourovka.«19.12»
