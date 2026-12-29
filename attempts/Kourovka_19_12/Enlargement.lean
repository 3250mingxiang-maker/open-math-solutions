import FormalConjecturesUtil

/-! Two local product identities and the uniform resource estimate in half.md. -/
namespace Kourovka.«19.12»

open Equiv Equiv.Perm

section
variable {α : Type*} [DecidableEq α] {x y σ : Perm α} {a b u v : α}

/-- Start on the extended set, with u and v fixed by y.
    The two new swaps go into x and y separately. -/
theorem fixed_enlargement (h : x * σ = y) (hu : y u = u) (hv : y v = v) :
    (swap (y b) v * x) * (σ * swap b v * swap a u) = swap (y a) u * y := by
  have hb : y * swap b v = swap (y b) v * y := by rw [mul_swap_eq_swap_mul, hv]
  have ha : y * swap a u = swap (y a) u * y := by rw [mul_swap_eq_swap_mul, hu]
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ x σ, h, mul_assoc _ y (swap b v), hb,
    ← mul_assoc, swap_mul_self, one_mul, ha]

/-- When the factors are already extended by a transposition, conjugating
    the second factor inserts two letters in the target. -/
theorem two_enlargement (h : x * σ = y) (hv : y v = u) :
    x * (σ * swap a v * swap (y a) u) = swap (y a) u * y * swap (y a) u := by
  rw [← mul_assoc, ← mul_assoc, h, mul_swap_eq_swap_mul y a v, hv]

end

/-- Saving from merging fewer transpositions, counted on any set of distinct
    nontrivial demand lengths. The positive contributions are at 2 through 39. -/
theorem distinct_demand_bound (s : Finset ℕ) (hs : ∀ k ∈ s, 2 ≤ k) :
    8 * s.card ≤ 4 * (∑ k ∈ s, k / 20) + 224 := by
  let f : ℕ → ℕ := fun k => 8 - 4 * (k / 20)
  have hsum : (∑ k ∈ s, f k) ≤ 224 := by
    let t := Finset.Ico 2 40
    have eq : (∑ k ∈ s, f k) = ∑ k ∈ s ∩ t, f k := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro k hk hn
      have hkn : k ∉ t := fun ht => hn (Finset.mem_inter.mpr ⟨hk, ht⟩)
      have h2 := hs k hk
      simp only [t, Finset.mem_Ico] at hkn
      dsimp [f]
      omega
    rw [eq]
    apply (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun k _ _ => Nat.zero_le (f k))).trans
    decide
  have hle : (∑ _k ∈ s, 8) ≤ ∑ k ∈ s, (4 * (k / 20) + f k) := by
    apply Finset.sum_le_sum
    intro k _
    dsimp [f]
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
  simpa [mul_comm] using hle.trans (Nat.add_le_add_left hsum (4 * ∑ k ∈ s, k / 20))

#print axioms fixed_enlargement
#print axioms two_enlargement
#print axioms distinct_demand_bound

end Kourovka.«19.12»
