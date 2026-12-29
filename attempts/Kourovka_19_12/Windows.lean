import FormalConjecturesUtil

/-! Matrix-free shear identities and the dimension calculation in
    linear_unipotent.md, §§6–7. -/
namespace Kourovka.«19.12»
namespace Windows

variable {K V L : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup L] [Module K L]

/-- H = I + x W F, with F x W = 0. -/
theorem shear_both (x : V ≃ₗ[K] V) (W : L →ₗ[K] V) (F : V →ₗ[K] L)
    (hz : ∀ a, F (x (W a)) = 0) (z : V) :
    (z + x (W (F z))) - x (W (F (z + x (W (F z))))) = z ∧
    (z - x (W (F z))) + x (W (F (z - x (W (F z))))) = z := by
  simp only [map_add, map_sub, hz, add_zero, sub_zero, add_sub_cancel_right,
    sub_add_cancel, and_self]

/-- The image formula N z = U F z - W (F x z + B F z), U = x W, B = F x U. -/
theorem full_deviation (x : V ≃ₗ[K] V) (W : L →ₗ[K] V) (F : V →ₗ[K] L)
    (z : V) :
    x.symm (x (z + x (W (F z))) - x (W (F (x (z + x (W (F z))))))) - z =
      x (W (F z)) - W (F (x z) + F (x (x (W (F z))))) := by
  rw [map_sub, x.symm_apply_apply, x.symm_apply_apply]
  simp only [map_add]
  abel

/-- Summing the number of disjoint windows in long invariant factors. -/
theorem long_mass {ι : Type*} (S : Finset ι) (d : ι → ℕ) (b r : ℕ)
    (hb : b = 3 ∨ b = 4) (hd : ∀ i ∈ S, b ≤ d i)
    (hc : ∑ i ∈ S, d i / b ≤ r-1) :
    ∑ i ∈ S, d i ≤ (2*b-1)*(r-1) := by
  calc
    _ ≤ ∑ i ∈ S, (2*b-1)*(d i / b) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hd i hi
      rcases hb with h | h <;> subst b <;> omega
    _ = (2*b-1) * ∑ i ∈ S, d i / b := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hc

/-- The residual dimension bounds in the two parities. -/
theorem dimension_bound (r h n big small : ℕ) (hr : 2 ≤ r) (hh : h ≤ 2*r)
    (hn : n = big + small)
    (hc : (big ≤ 5*(r-1) ∧ small ≤ 2*h-1+2*r) ∨
          (big ≤ 7*(r-1) ∧ small ≤ 2*h-1+2*r+3*r)) :
    n ≤ 16*r-8 := by
  omega

#print axioms shear_both
#print axioms full_deviation
#print axioms long_mass
#print axioms dimension_bound
end Windows
end Kourovka.«19.12»
