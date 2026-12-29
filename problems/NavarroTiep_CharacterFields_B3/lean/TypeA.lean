module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The arithmetic obstruction to a disconnected projective centralizer

The positive entries of the list are eigenvalue multiplicities, one per
orbit of the scalar stabilizer. The hypothesis on factorial valuations is
what follows from the Sylow order comparison in the paper argument.
-/

@[expose] public section
namespace NavarroTiepCharacterFieldsConjecture.TypeA

def v (p n : ℕ) := n.factorial.factorization p

theorem superadd (p a b : ℕ) : v p a + v p b ≤ v p (a+b) := by
  have h := (Nat.factorization_le_iff_dvd
    (mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero) (a+b).factorial_ne_zero).mpr
    (Nat.factorial_mul_factorial_dvd_factorial_add a b) p
  rw [Nat.factorization_mul a.factorial_ne_zero b.factorial_ne_zero] at h
  exact h

theorem step {p m : ℕ} (hp : p.Prime) (hm : 0 < m) : p*v p m + 1 ≤ v p (p*m) := by
  have hn : p.digits m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have hpos : 0 < (p.digits m).sum :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hm.ne'))
      (List.le_sum_of_mem (List.getLast_mem hn))
  have he := Nat.sub_one_mul_factorization_factorial (n := m) hp
  rw [Nat.sub_mul, one_mul] at he
  unfold v
  rw [Nat.factorization_factorial_mul hp]
  omega

def cost (e : ℕ) := e + (e - 1)

theorem growth {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (e : ℕ) :
    p^e * v p m + cost e ≤ v p (p^e * m) := by
  induction e with
  | zero => simp [cost]
  | succ e ih =>
    rw [pow_succ', mul_assoc, mul_assoc]
    refine le_trans ?_ (step hp (Nat.mul_pos (pow_pos hp.pos e) hm))
    have h₁ := Nat.mul_le_mul_left p ih
    rw [Nat.mul_add] at h₁
    have h₂ := Nat.mul_le_mul_right (cost e) hp.two_le
    unfold cost at *
    omega

theorem list_growth {p : ℕ} (hp : p.Prime) (e : ℕ) (ms : List ℕ)
    (hm : ∀ m ∈ ms, 0 < m) :
    p^e * (ms.map (v p)).sum + ms.length * cost e ≤ v p (p^e * ms.sum) := by
  induction ms with
  | nil => simp [v]
  | cons m ms ih =>
    have h₁ := growth hp (hm m (List.mem_cons_self ..)) e
    have h₂ := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    exact le_trans (by omega) (superadd p (p^e * m) (p^e * ms.sum))

/-- If nonidentity scalars stabilize the eigenvalue multiset, the degree
condition forces exactly one orbit of length p. -/
theorem single_orbit {p e : ℕ} (hp : p.Prime) (he : 0 < e) (ms : List ℕ)
    (hne : ms ≠ []) (hm : ∀ m ∈ ms, 0 < m)
    (hindex : v p (p^e * ms.sum) ≤ p^e * (ms.map (v p)).sum + e) :
    e = 1 ∧ ms.length = 1 := by
  have h := (list_growth hp e ms hm).trans hindex
  have hl : 1 ≤ ms.length := List.length_pos_iff.mpr hne
  have h₁ := Nat.mul_le_mul_right (cost e) hl
  rw [one_mul] at h₁
  have heq : e = 1 := by unfold cost at *; omega
  rw [heq] at h
  simp only [cost, Nat.sub_self, Nat.add_zero, mul_one] at h
  exact ⟨heq, by omega⟩

#print axioms single_orbit

end NavarroTiepCharacterFieldsConjecture.TypeA