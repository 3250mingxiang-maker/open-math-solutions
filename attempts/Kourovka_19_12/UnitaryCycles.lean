import FormalConjecturesUtil

/-! The linear algebra behind the cyclic packet argument in unitary_cycles.md.
B forgets order, J chooses a word for each occupancy vector. -/
namespace Kourovka.«19.12».UnitaryCycles
open Finset

theorem shifts {R ι : Type*} [Semiring R] (p k : ℕ) [Fact p.Prime] [CharP R p]
    (s : Finset ι) (D : ι → R) (hc : ∀ i j, Commute (D i) (D j))
    (ho : ∀ i, D i ^ (p^k) = 1) :
    (∑ i ∈ s, D i) ^ (p^k) = ∑ _i ∈ s, (1:R) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp := (Fact.out : p.Prime).pos
    simp [zero_pow (pow_ne_zero k hp.ne')]
  | @insert a s ha ih =>
    have c : Commute (D a) (∑ i ∈ s, D i) := by
      change D a * _ = _ * D a
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl (fun j _ => (hc a j).eq)
    rw [sum_insert ha, sum_insert ha, add_pow_char_pow_of_commute p k c, ho, ih]

variable {K X W : Type*} [Field K] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

theorem descend (A : Matrix X X K) (B : Matrix X W K) (D : Matrix W W K)
    (h : A * B = B * D) (k : ℕ) : A ^ k * B = B * D ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

theorem permutation (A : Matrix X X K) (h : A.det ≠ 0) :
    ∃ π : Equiv.Perm X, ∀ i, A (π i) i ≠ 0 := by
  classical
  by_contra! hn
  apply h
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro π _
  obtain ⟨i,hi⟩ := hn π
  rw [prod_eq_zero (mem_univ i) hi, smul_zero]

theorem packet_matching {ι : Type*} [Nonempty W]
    (p k : ℕ) [Fact p.Prime] [CharP K p] (s : Finset ι)
    (D : ι → Matrix W W K) (A : Matrix X X K)
    (B : Matrix X W K) (J : Matrix W X K)
    (hc : ∀ i j, Commute (D i) (D j)) (ho : ∀ i, D i ^ (p^k) = 1)
    (hj : B * J = 1) (he : A * B = B * ∑ i ∈ s, D i)
    (hs : (s.card:K) ≠ 0) :
    ∃ π : Equiv.Perm X, ∀ i, A (π i) i ≠ 0 := by
  have hd := descend A B _ he (p^k)
  rw [shifts p k s D hc ho] at hd
  have hh : A^(p^k) = (s.card:K) • (1 : Matrix X X K) := by
    calc
      _ = A^(p^k) * (B * J) := by rw [hj, Matrix.mul_one]
      _ = (B * ∑ _i ∈ s, (1:Matrix W W K)) * J := by rw [← Matrix.mul_assoc, hd]
      _ = _ := by rw [Finset.sum_const, Matrix.mul_nsmul, Matrix.mul_one,
        Matrix.nsmul_mul, hj, Nat.cast_smul_eq_nsmul]
  have hp := (Fact.out : p.Prime).pos
  apply permutation
  intro hn
  have ha := congrArg Matrix.det hh
  rw [Matrix.det_pow, hn, zero_pow (pow_ne_zero k hp.ne'), Matrix.det_smul,
    Matrix.det_one, mul_one] at ha
  exact pow_ne_zero _ hs ha.symm

#print axioms shifts
#print axioms descend
#print axioms permutation
#print axioms packet_matching
end Kourovka.«19.12».UnitaryCycles

