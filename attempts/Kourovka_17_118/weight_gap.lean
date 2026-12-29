import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/- Linear step of the power-depth obstruction in solution.md. The Lie reduction
and its group-theoretic hypotheses are separate from this file. -/
namespace Kourovka.«17.118».WeightGap
open Finset

/-- A nonzero joint eigenvector written as a sum of joint eigenvectors
must have a summand of the same character. No independence hypothesis
on the summands or commutativity hypothesis on the operators is needed. -/
theorem matching_character {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : J → V →ₗ[F] V) (χ : J → F) (μ : I → J → F)
    (s : Finset I) (x : I → V)
    (hn : ∑ i ∈ s, x i ≠ 0)
    (ht : ∀ j, T j (∑ i ∈ s, x i) = χ j • ∑ i ∈ s, x i)
    (hx : ∀ i ∈ s, ∀ j, T j (x i) = μ i j • x i) :
    ∃ i ∈ s, (x i ≠ 0 ∧ ∀ j, μ i j = χ j) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp at hn
  | @insert a s ha ih =>
    have hr : ∀ i ∈ s, ∀ j, T j (x i) = μ i j • x i :=
      fun i hi => hx i (mem_insert_of_mem hi)
    by_cases hzero : x a = 0
    · simp only [sum_insert ha, hzero, zero_add] at hn ht
      obtain ⟨i,hi,h⟩ := ih x hn ht hr
      exact ⟨i,mem_insert_of_mem hi,h⟩
    by_cases heq : ∀ j, μ a j = χ j
    · exact ⟨a,mem_insert_self _ _,hzero,heq⟩
    obtain ⟨j,hj⟩ := not_forall.mp heq
    let y := fun i => (μ i j - μ a j) • x i
    have hy : ∑ i ∈ s, y i = (χ j - μ a j) • ∑ i ∈ insert a s, x i := by
      calc
        _ = ∑ i ∈ insert a s, y i := by simp [sum_insert ha, y]
        _ = ∑ i ∈ insert a s, (T j (x i) - μ a j • x i) := by
          apply sum_congr rfl
          intro i hi
          rw [hx i hi j, ← sub_smul]
        _ = _ := by rw [sum_sub_distrib, ← map_sum, ht, ← Finset.smul_sum, sub_smul]
    have yn : ∑ i ∈ s, y i ≠ 0 := by
      rw [hy]
      intro h
      apply hn
      rw [← inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hj)) (∑ i ∈ insert a s, x i),
        h, smul_zero]
    have yt : ∀ k, T k (∑ i ∈ s, y i) = χ k • ∑ i ∈ s, y i := by
      intro k
      rw [hy, map_smul, ht k, smul_comm]
    have yy : ∀ i ∈ s, ∀ k, T k (y i) = μ i k • y i := by
      intro i hi k
      dsimp [y]
      rw [map_smul, hr i hi k, smul_comm]
    obtain ⟨i,hi,hnz,h⟩ := ih y yn yt yy
    exact ⟨i,mem_insert_of_mem hi,fun e => hnz (by simp [y,e]),h⟩

/-- Zero and the units together detect the positive reduced exponent. -/
theorem positive_character {p : ℕ} [Fact p.Prime] (a b : ℕ)
    (ha : 0 < a) (hp : a ≤ p - 1)
    (eq : ∀ t : ZMod p, t ^ b = t ^ a) :
    ∃ k : ℕ, b = a + (p - 1) * k := by
  have hb : b ≠ 0 := by
    intro h
    have hz := eq 0
    rw [h, pow_zero, zero_pow ha.ne'] at hz
    exact one_ne_zero hz
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hu : x ^ a = x ^ b := by
    apply Units.ext
    simpa using (eq (x : ZMod p)).symm
  have he := pow_eq_pow_iff_modEq.mp hu
  rw [orderOf_eq_card_of_forall_mem_zpowers hx, Nat.card_units,
    Nat.card_eq_fintype_card, ZMod.card] at he
  by_cases h : a ≤ b
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h).mp he
    exact ⟨k, by omega⟩
  · have hd := (Nat.modEq_iff_dvd' (by omega : b ≤ a)).mp he.symm
    have := Nat.le_of_dvd (by omega : 0 < a - b) hd
    omega

/-- Equation (3) for an arbitrary finite set of positive functional weights.
The operator equations are the hypotheses supplied by the group argument. -/
theorem depth_progression {p : ℕ} [Fact p.Prime] {V I J : Type*} [Fintype J]
    [AddCommGroup V] [Module (ZMod p) V]
    (T : J → ZMod p → V →ₗ[ZMod p] V)
    (n : ℕ) (s : Finset I) (x : I → V) (wt : I → J → ℕ) (a : J → ℕ)
    (ha : ∀ j, 0 < a j ∧ a j ≤ p - 1)
    (hn : ∑ i ∈ s, x i ≠ 0)
    (ht : ∀ j t, T j t (∑ i ∈ s, x i) = t ^ a j • ∑ i ∈ s, x i)
    (hx : ∀ i ∈ s, ∀ j t, T j t (x i) = t ^ wt i j • x i)
    (total : ∀ i ∈ s, ∑ j, wt i j = n) :
    ∃ i ∈ s, x i ≠ 0 ∧ ∃ b : J → ℕ,
      (∀ j, wt i j = a j + (p - 1) * b j) ∧ n = (∑ j, a j) + (p - 1) * (∑ j, b j) := by
  obtain ⟨i,hi,hnz,h⟩ := matching_character
    (fun z : J × ZMod p => T z.1 z.2) (fun z => z.2 ^ a z.1)
    (fun i z => z.2 ^ wt i z.1) s x hn (fun z => ht z.1 z.2)
    (fun i hi z => hx i hi z.1 z.2)
  have hw (j : J) := positive_character (p := p) (a j) (wt i j)
    (ha j).1 (ha j).2 (fun t => h (j,t))
  choose b hb using hw
  refine ⟨i,hi,hnz,b,hb,?_⟩
  rw [← total i hi]
  simp_rw [hb, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem capped_five (b a : ℕ) (hb : b ≤ 6) (ha : a = 4 ∨ a = 3)
    (eq : ∀ t : ZMod 5, t ^ b = t ^ a) : b = a := by
  have small : ∀ i : Fin 7, ∀ k : Fin 2,
      ((0 : ZMod 5) ^ (i : ℕ) = 0 ^ (3 + (k : ℕ))) →
      ((2 : ZMod 5) ^ (i : ℕ) = 2 ^ (3 + (k : ℕ))) → (i : ℕ) = 3 + (k : ℕ) := by
    decide
  rcases ha with rfl | rfl
  · exact small ⟨b,by omega⟩ 1 (eq 0) (eq 2)
  · exact small ⟨b,by omega⟩ 0 (eq 0) (eq 2)

/-- Apply this in the lower central factor containing the power. Its nonzero
image is the sum of the indicated scaled Lie words of common weight n.
The six-occurrence cap is an input, checked separately by audit5.py. -/
theorem depth_five {V I : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    (T : Fin 4 → ZMod 5 → V →ₗ[ZMod 5] V)
    (n : ℕ) (s : Finset I) (x : I → V) (wt : I → Fin 4 → ℕ)
    (hn : ∑ i ∈ s, x i ≠ 0)
    (ht : ∀ j t, T j t (∑ i ∈ s, x i) =
      t ^ (if j = 0 then 4 else 3 : ℕ) • ∑ i ∈ s, x i)
    (hx : ∀ i ∈ s, ∀ j t, T j t (x i) = t ^ wt i j • x i)
    (cap : ∀ i ∈ s, ∀ j, wt i j ≤ 6)
    (total : ∀ i ∈ s, ∑ j, wt i j = n) : n = 13 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let a : Fin 4 → ℕ := fun j => if j = 0 then 4 else 3
  obtain ⟨i,hi,_,h⟩ := matching_character
    (fun p : Fin 4 × ZMod 5 => T p.1 p.2) (fun p => p.2 ^ a p.1)
    (fun i p => p.2 ^ wt i p.1) s x hn (fun p => ht p.1 p.2)
    (fun i hi p => hx i hi p.1 p.2)
  have hw : wt i = a := by
    funext j
    apply capped_five _ _ (cap i hi j) _ (fun t => h (j,t))
    unfold a
    split <;> simp
  rw [← total i hi, hw, Fin.sum_univ_four]
  unfold a
  decide

#print axioms matching_character
#print axioms positive_character
#print axioms depth_progression
#print axioms depth_five
end Kourovka.«17.118».WeightGap
