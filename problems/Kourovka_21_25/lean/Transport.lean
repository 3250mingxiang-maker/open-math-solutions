import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A combinatorial bound for the character argument in solution.md.
Entries are integers so that subtraction is ordinary subtraction.
-/

namespace SylowTransport
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

private lemma heavy (u v : I → ℤ) (a b : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : ∑ i, u i = a) (hb : ∑ i, v i = b)
    (cap : ∀ i, 2 * (u i + v i) ≤ a + b) (k : I) (hk : a < 2 * u k) :
    2 * ∑ i, u i * v i < a * b := by
  classical
  have urest := add_sum_erase univ u (mem_univ k)
  have vrest := add_sum_erase univ v (mem_univ k)
  have rest : ∑ i ∈ univ.erase k, u i * v i ≤ (a - u k) * (b - v k) := by
    rw [show a - u k = ∑ i ∈ univ.erase k, u i by linarith, sum_mul]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hu i)
    have ht := single_le_sum (f := v) (fun i _ => hv i) hi
    linarith
  have hk' : 2 * v k < b := by linarith [cap k]
  have hprod := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hk')
  rw [← add_sum_erase univ (fun i => u i * v i) (mem_univ k)]
  nlinarith

/-- Compare one column to all other columns together, including the equality case. -/
theorem split_bound (u v : I → ℤ) (a b : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : ∑ i, u i = a) (hb : ∑ i, v i = b)
    (cap : ∀ i, 2 * (u i + v i) ≤ a + b) (pa : 0 < a) (pb : 0 < b) :
    2 * ∑ i, u i * v i ≤ a * b ∧
      ((∃ k, 0 < u k + v k ∧ 2 * (u k + v k) < a + b) →
        2 * ∑ i, u i * v i < a * b) := by
  by_cases hx : ∃ i, a < 2 * u i
  · obtain ⟨k,hk⟩ := hx
    have h := heavy u v a b hu hv ha hb cap k hk
    exact ⟨h.le, fun _ => h⟩
  by_cases hy : ∃ i, b < 2 * v i
  · obtain ⟨k,hk⟩ := hy
    have h := heavy v u b a hv hu hb ha (by intro i; linarith [cap i]) k hk
    rw [mul_comm b, show (∑ i, v i * u i) = ∑ i, u i * v i from
      sum_congr rfl fun i _ => mul_comm _ _] at h
    exact ⟨h.le, fun _ => h⟩
  push Not at hx hy
  have x (i : I) : 2 * (u i * v i) ≤ a * v i := by
    nlinarith [mul_le_mul_of_nonneg_right (hx i) (hv i)]
  have y (i : I) : 2 * (u i * v i) ≤ u i * b := by
    nlinarith [mul_le_mul_of_nonneg_left (hy i) (hu i)]
  constructor
  · rw [← hb, mul_sum, mul_sum]
    exact sum_le_sum fun i _ => x i
  rintro ⟨k,hk,hs⟩
  by_cases h : 0 < v k ∧ 2 * u k < a
  · rw [← hb, mul_sum, mul_sum]
    apply sum_lt_sum (fun i _ => x i)
    exact ⟨k, mem_univ _, by nlinarith [mul_lt_mul_of_pos_right h.2 h.1]⟩
  have h' : 0 < u k ∧ 2 * v k < b := by
    specialize hx k
    specialize hy k
    have := hu k
    have := hv k
    omega
  rw [← ha, mul_sum, sum_mul]
  apply sum_lt_sum (fun i _ => y i)
  exact ⟨k, mem_univ _, by nlinarith [mul_lt_mul_of_pos_left h'.2 h'.1]⟩

/-- The number of ordered pairs in the same row and different columns is at most
half the number in different columns. Strictness holds if the rows are not two halves. -/
theorem transport [Nonempty J] (w : I → J → ℤ) (m : I → ℤ) (c : J → ℤ) (n : ℤ)
    (pos : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j = m i)
    (col : ∀ j, ∑ i, w i j = c j) (total : ∑ i, m i = n)
    (cap : ∀ i, 2 * m i ≤ n) (proper : ∀ j, 0 < c j ∧ c j < n) :
    2 * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) ≤ n ^ 2 - ∑ j, c j ^ 2 ∧
      ((∃ i, 0 < m i ∧ 2 * m i < n) →
        2 * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) < n ^ 2 - ∑ j, c j ^ 2) := by
  have cols : ∑ j, c j = n := by
    simp_rw [← col]
    rw [sum_comm]
    simpa only [row] using total
  have bound (j : J) := split_bound (fun i => w i j) (fun i => m i - w i j)
    (c j) (n - c j) (fun i => pos i j)
    (by intro i; exact sub_nonneg.mpr ((single_le_sum (f := w i)
      (fun k _ => pos i k) (mem_univ j)).trans_eq (row i))) (col j)
    (by rw [sum_sub_distrib, total, col])
    (by intro i; linarith [cap i]) (proper j).1 (sub_pos.mpr (proper j).2)
  have left : 2 * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) =
      ∑ j, 2 * ∑ i, w i j * (m i - w i j) := by
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, row, pow_two]
  have right : n ^ 2 - ∑ j, c j ^ 2 = ∑ j, c j * (n - c j) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, cols, pow_two]
  rw [left, right]
  have hle := fun j (_ : j ∈ (univ : Finset J)) => (bound j).1
  refine ⟨sum_le_sum hle, ?_⟩
  rintro ⟨i,hi,hcap⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  exact sum_lt_sum hle ⟨j, mem_univ _, (bound j).2 ⟨i, by linarith, by linarith⟩⟩

/-- A version with an arbitrary upper bound M on the row sizes. -/
theorem split_general (u v : I → ℤ) (a b M : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : ∑ i, u i = a) (hb : ∑ i, v i = b)
    (cap : ∀ i, u i + v i ≤ M) (pa : 0 < a) (pb : 0 < b) :
    (a+b) * ∑ i, u i * v i ≤ M * (a * b) ∧
      ((∃ k, 0 < u k + v k ∧ u k + v k < M) →
        (a+b) * ∑ i, u i * v i < M * (a * b)) := by
  let f := fun i => b^2 * u i + a^2 * v i
  have aux (i : I) : (a+b)^2 * (u i * v i) ≤ (u i + v i) * f i := by
    dsimp [f]
    nlinarith only [sq_nonneg (b*u i - a*v i)]
  have fpos (i : I) : 0 ≤ f i := add_nonneg
    (mul_nonneg (sq_nonneg b) (hu i)) (mul_nonneg (sq_nonneg a) (hv i))
  have point (i : I) (_ : i ∈ (univ : Finset I)) :
      (a+b)^2 * (u i * v i) ≤ M * f i :=
    (aux i).trans (mul_le_mul_of_nonneg_right (cap i) (fpos i))
  have left : (a+b) * ((a+b) * ∑ i, u i * v i) =
      ∑ i, (a+b)^2 * (u i * v i) := by rw [← mul_assoc, ← pow_two, mul_sum]
  have right : (a+b) * (M * (a * b)) = ∑ i, M * f i := by
    dsimp [f]
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ha, hb]
    ring
  have h := add_pos pa pb
  constructor
  · apply le_of_mul_le_mul_left _ h
    rw [left, right]
    exact sum_le_sum point
  rintro ⟨k,hk,hl⟩
  have fp : 0 < f k := by
    have ha2 : 0 < a^2 := pow_pos pa _
    have hb2 : 0 < b^2 := pow_pos pb _
    rcases (hu k).eq_or_lt with he|hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hb2.le (hu k))
        (mul_pos ha2 (by linarith))
    exact add_pos_of_pos_of_nonneg (mul_pos hb2 hp) (mul_nonneg ha2.le (hv k))
  apply lt_of_mul_lt_mul_left _ h.le
  rw [left, right]
  exact sum_lt_sum point ⟨k, mem_univ _, (aux k).trans_lt (mul_lt_mul_of_pos_right hl fp)⟩

theorem transport_general [Nonempty J] (w : I → J → ℤ) (m : I → ℤ) (c : J → ℤ) (n M : ℤ)
    (pos : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j = m i)
    (col : ∀ j, ∑ i, w i j = c j) (total : ∑ i, m i = n)
    (cap : ∀ i, m i ≤ M) (proper : ∀ j, 0 < c j ∧ c j < n) :
    n * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) ≤ M * (n ^ 2 - ∑ j, c j ^ 2) ∧
      ((∃ i, 0 < m i ∧ m i < M) →
        n * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) < M * (n ^ 2 - ∑ j, c j ^ 2)) := by
  have cols : ∑ j, c j = n := by
    simp_rw [← col]
    rw [sum_comm]
    simpa only [row] using total
  have bound (j : J) := split_general (fun i => w i j) (fun i => m i - w i j)
    (c j) (n - c j) M (fun i => pos i j)
    (by intro i; exact sub_nonneg.mpr ((single_le_sum (f := w i)
      (fun k _ => pos i k) (mem_univ j)).trans_eq (row i))) (col j)
    (by rw [sum_sub_distrib, total, col])
    (by intro i; linarith [cap i]) (proper j).1 (sub_pos.mpr (proper j).2)
  have left : n * ∑ i, (m i ^ 2 - ∑ j, w i j ^ 2) =
      ∑ j, (c j + (n - c j)) * ∑ i, w i j * (m i - w i j) := by
    simp_rw [add_sub_cancel]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, row, pow_two]
  have right : M * (n ^ 2 - ∑ j, c j ^ 2) = ∑ j, M * (c j * (n - c j)) := by
    rw [← mul_sum]
    congr 1
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, cols, pow_two]
  rw [left, right]
  have hle := fun j (_ : j ∈ (univ : Finset J)) => (bound j).1
  refine ⟨sum_le_sum hle, ?_⟩
  rintro ⟨i,hi,hcap⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  exact sum_lt_sum hle ⟨j, mem_univ _, (bound j).2 ⟨i, by linarith, by linarith⟩⟩

end SylowTransport

#print axioms SylowTransport.split_bound
#print axioms SylowTransport.transport
#print axioms SylowTransport.transport_general
