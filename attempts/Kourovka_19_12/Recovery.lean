import FormalConjecturesUtil

/-! Scalar ambiguity and polynomial recoverability in the Round 4 proofs. -/
namespace Kourovka.«19.12».Recovery

/-- An integral multiplicity function cannot drift by an invariant
difference under a permutation of finite order. The index set may be infinite. -/
theorem cancel_orbit {α : Type*} (σ : α → α) (g u v : α → ℤ)
    (n : ℕ) (hn : n ≠ 0) (ho : ∀ i, σ^[n] i = i)
    (hu : ∀ i, u (σ i) = u i) (hv : ∀ i, v (σ i) = v i)
    (he : ∀ i, g i + u i = g (σ i) + v (σ i)) :
    u = v ∧ ∀ i, g i = g (σ i) := by
  have step (k : ℕ) (i : α) :
      g (σ^[k] i) = g i + (k : ℤ)*(u i - v i) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih (σ i), hu, hv, Nat.cast_succ]
      have hi := he i
      rw [hv] at hi
      linear_combination -hi
  have eq (i : α) : u i = v i := by
    have h := step n i
    rw [ho, eq_comm, add_eq_left] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn))
  refine ⟨funext eq, fun i => ?_⟩
  have h := he i
  rw [hv, eq] at h
  exact add_right_cancel h

/-- The position in the middle of a constant run survives all the
prime-power threshold tests under a bounded change of their counts. -/
theorem middle_test (k a b u : ℕ) (h₁ : a + u < k ∨ k + u ≤ a)
    (h₂ : a ≤ b + u) (h₃ : b ≤ a + u) :
    (k ≤ a ↔ k ≤ b) := by omega

open Polynomial
variable {K : Type*} [Field K]

theorem substitution (Q : K[X]) (hq : 0 < Q.natDegree) :
    Function.Injective (fun P : K[X] => P.comp Q) := by
  intro A B he
  have h : (A-B).comp Q = 0 := by
    rw [sub_comp, sub_eq_zero]
    exact he
  rcases comp_eq_zero_iff.mp h with h | h
  · exact sub_eq_zero.mp h
  · have hzero := congrArg natDegree h.2
    rw [natDegree_C] at hzero
    omega

/-- Distinct degrees suffice to read the free parameters of a determinant
expansion over an arbitrary field. -/
theorem read_coefficients {ι : Type*} [Fintype ι]
    (P : ι → K[X]) (hn : ∀ i, P i ≠ 0)
    (hd : Function.Injective (fun i => (P i).natDegree)) (Q : K[X]) :
    Function.Injective (fun a : ι → K => Q + ∑ i, a i • P i) := by
  classical
  intro a b he
  change Q + (∑ i, a i • P i) = Q + ∑ i, b i • P i at he
  have h := add_left_cancel he
  let S := Finset.univ.filter (fun i => a i ≠ b i)
  by_contra hne
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S (fun j => (P j).natDegree) hs
  have hz : ∑ j, (a j - b j) • P j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  let L : K[X] →ₗ[K] K := lcoeff K (P i).natDegree
  have hc := congrArg L hz
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hc
  · rw [map_smul, smul_eq_mul] at hc
    have hnz : L (P i) ≠ 0 := by
      change (P i).coeff (P i).natDegree ≠ 0
      rw [coeff_natDegree, ne_eq, leadingCoeff_eq_zero]
      exact hn i
    exact (Finset.mem_filter.mp hi).2 (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hnz))
  · intro j _ hji
    by_cases heq : a j = b j
    · simp [heq]
    · have hle := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩)
      have hlt : (P j).natDegree < (P i).natDegree :=
        lt_of_le_of_ne hle (fun e => hji (hd e))
      rw [map_smul]
      have h0 : L (P j) = 0 := coeff_eq_zero_of_natDegree_lt hlt
      rw [h0,smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- One more prime enters the mark before a second degree can use the same top. -/
theorem menu_jump (d e k : ℕ) (hs : e = d + k) (hk : d < k) :
    2*d+1 ≤ e := by omega

/-- The trace after conjugating Q by I + z u f, expressed as a product of
endomorphisms. Here H represents u f. -/
theorem quadratic_identity {R : Type*} [Ring R] (P Q H : R) :
    P * (1 + H) * Q * (1 - H) = P*Q + (P*H*Q - P*Q*H) - P*H*Q*H := by
  noncomm_ring

#print axioms cancel_orbit
#print axioms middle_test
#print axioms substitution
#print axioms read_coefficients
#print axioms menu_jump
#print axioms quadratic_identity
end Kourovka.«19.12».Recovery
