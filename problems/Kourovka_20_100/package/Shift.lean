import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
The weighted determinant test for the prime blocks of Kourovka 20.100.
The classification of words and the large integer calculations are external.
Each hypothesis of the rank criterion is displayed explicitly.
-/
namespace Kourovka.«20.100».Shift
open Matrix Equiv
variable {K : Type*} [CommRing K] {n : ℕ}

noncomputable def powers (a : Fin n → K) (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => a i ^ e j

def sh (w : Fin n → ℕ) (τ : Perm (Fin n)) (j : Fin n) : ℕ :=
  j.val + w (τ j)

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : K)

/-- The weights are arbitrary natural numbers. For the balanced test they are 0,1,2. -/
theorem weighted (a b : Fin n → K) (w : Fin n → ℕ) :
    (∑ σ : Perm (Fin n), ε σ * (∏ i, a (σ i) ^ w i) *
      (vandermonde fun i => b i * a (σ i)).det) =
    ∑ τ : Perm (Fin n), (∏ j, b (τ j) ^ j.val) * (powers a (sh w τ)).det := by
  classical
  simp only [det_apply', vandermonde_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  let F : Perm (Fin n) → K := fun π =>
    (∏ j, b (τ j) ^ j.val) * (ε π * ∏ j, powers a (sh w τ) (π j) j)
  refine Eq.trans ?_ ((Group.mulRight_bijective τ).sum_comp F)
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hwt : (∏ i, a (σ i) ^ w i) = ∏ j, a (σ (τ j)) ^ w (τ j) :=
    (Equiv.prod_comp τ (fun i => a (σ i) ^ w i)).symm
  rw [hwt]
  simp only [F, powers, sh, Matrix.of_apply, Equiv.Perm.mul_apply, map_mul,
    Units.val_mul, Int.cast_mul, pow_add, mul_pow, Finset.prod_mul_distrib]
  ring

lemma zero_if_repeated (a : Fin n → K) (e : Fin n → ℕ) (h : ¬ Function.Injective e) :
    (powers a e).det = 0 := by
  obtain ⟨i,j,hij,hn⟩ := Function.not_injective_iff.mp h
  exact det_zero_of_column_eq hn (fun k => by simp [powers,hij])

lemma reorder (a : Fin n → K) (e : Fin n → ℕ) (π : Perm (Fin n)) :
    (powers a (e ∘ π)).det = ε π * (powers a e).det :=
  det_permute' π (powers a e)

lemma base_ne [IsDomain K] (a : Fin n → K) (ha : Function.Injective a) (hn : ∀ i, a i ≠ 0) :
    (powers a (fun j => j.val + 1)).det ≠ 0 := by
  have he : powers a (fun j => j.val + 1) = Matrix.of (fun i j => a i * vandermonde a i j) := by
    ext i j
    simp [powers, vandermonde_apply, pow_succ']
  rw [he, det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))
    (det_vandermonde_ne_zero_iff.mpr ha)

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- `signs` contains the sign of the sorting permutation, or zero at a repeated
exponent. The summation here is computed by products of smaller permanents. -/
noncomputable def coeff (b : Fin n → K) (code : Ω → Perm (Fin n) → ι)
    (signs : Ω → Perm (Fin n) → K) (u : Ω) (i : ι) : K :=
  ∑ τ : Perm (Fin n), if code u τ = i then
    (∏ j, b (τ j) ^ j.val) * signs u τ else 0

/-- A sufficient rank condition involving only the positions and the shifts.
Only the distinguished coordinate of a kernel vector has to vanish. -/
theorem rank_test [IsDomain K] (a b : Fin n → K) (ha : Function.Injective a)
    (hn : ∀ i, a i ≠ 0) (w : Ω → Fin n → ℕ) (e : ι → Fin n → ℕ)
    (base : ι) (hb : e base = fun j => j.val+1)
    (code : Ω → Perm (Fin n) → ι) (signs : Ω → Perm (Fin n) → K)
    (hc : ∀ u τ, (¬ Function.Injective (sh (w u) τ) ∧ signs u τ = 0) ∨
      ∃ π : Perm (Fin n), sh (w u) τ = e (code u τ) ∘ π ∧ signs u τ = ε π)
    (hr : ∀ d : ι → K, (∀ u, ∑ i, coeff b code signs u i * d i = 0) → d base = 0) :
    ∃ σ : Perm (Fin n), Function.Injective (fun i => b i * a (σ i)) := by
  classical
  by_contra! bad
  have hz (σ : Perm (Fin n)) : (vandermonde (fun i => b i * a (σ i))).det = 0 :=
    by_contra fun h => bad σ (det_vandermonde_ne_zero_iff.mp h)
  have hi (u : Ω) (τ : Perm (Fin n)) :
      (powers a (sh (w u) τ)).det = signs u τ * (powers a (e (code u τ))).det := by
    rcases hc u τ with ⟨h,h'⟩ | ⟨π,h,h'⟩
    · rw [zero_if_repeated a _ h, h', zero_mul]
    · rw [h, h', reorder]
  apply base_ne a ha hn
  rw [← hb]
  apply hr (fun i => (powers a (e i)).det)
  intro u
  have h := weighted a b (w u)
  simp only [hz, mul_zero, Finset.sum_const_zero] at h
  refine Eq.trans ?_ h.symm
  simp only [coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [hi, mul_assoc, ite_mul]

#print axioms weighted
#print axioms zero_if_repeated
#print axioms reorder
#print axioms base_ne
#print axioms rank_test
end Kourovka.«20.100».Shift

