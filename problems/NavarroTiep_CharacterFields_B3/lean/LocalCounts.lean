module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The finite counting argument for a linear twist

An index labels a single copy of a linear constituent, so repeated labels
implement arbitrary nonnegative multiplicities. The action on labels is
recorded explicitly. No representation-theoretic existence result is assumed
as a new axiom.
-/

@[expose] public section

namespace NavarroTiepCharacterFieldsConjecture.LocalCounts

open Function

variable {I X : Type*} [Finite I] [CommGroup X] {p b n : ℕ}

/-- The order test for the layer p^(b+2), expressed using powers alone. -/
def InLayer (p b : ℕ) (x : X) : Prop :=
  x ^ (p ^ (b+2)) = 1 ∧ x ^ (p ^ (b+1)) ≠ 1

/-- Count the fixed labels in an invariant subfamily modulo p. -/
theorem subcount (hp : p.Prime) (T : I → I) (ht : T^[p^n] = id)
    (Q : I → Prop) (hs : ∀ i, Q i → Q (T i)) :
    Nat.card {i // Q i} ≡ Nat.card {i : {i // Q i} // T i.val = i.val} [MOD p] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S : {i // Q i} → {i // Q i} := fun i => ⟨T i.val, hs i.val i.property⟩
  have comm : Semiconj Subtype.val S T := fun _ => rfl
  have hS : S^[p^n] = id := by
    funext i
    apply Subtype.ext
    exact (comm.iterate_right (p^n) i).trans (congrFun ht i.val)
  let e : fixedPoints S ≃ {i : {i // Q i} // T i.val = i.val} :=
    { toFun := fun i => ⟨i.val, congrArg Subtype.val (show S i.val = i.val from i.property)⟩
      invFun := fun i => ⟨i.val, Subtype.ext i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  let _ := Fintype.ofFinite {i // Q i}
  simpa only [Nat.card_eq_fintype_card] using Equiv.Perm.card_fixedPoints_modEq hS

theorem subcount_all_fixed (hp : p.Prime) (T : I → I) (ht : T^[p^n] = id)
    (Q : I → Prop) (hs : ∀ i, Q i → Q (T i)) (hf : ∀ i, T i = i → Q i) :
    Nat.card {i // Q i} ≡ Nat.card I [MOD p] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let e : {i : {i // Q i} // T i.val = i.val} ≃ fixedPoints T :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨⟨i.val, hf i.val i.property⟩, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (subcount hp T ht Q hs).trans ?_
  rw [Nat.card_congr e]
  let _ := Fintype.ofFinite I
  simpa only [Nat.card_eq_fintype_card] using (Equiv.Perm.card_fixedPoints_modEq ht).symm

theorem subcount_no_fixed (hp : p.Prime) (T : I → I) (ht : T^[p^n] = id)
    (Q : I → Prop) (hs : ∀ i, Q i → Q (T i)) (hf : ∀ i, Q i → T i ≠ i) :
    p ∣ Nat.card {i // Q i} := by
  have h := subcount hp T ht Q hs
  have : IsEmpty {i : {i // Q i} // T i.val = i.val} :=
    ⟨fun i => hf i.val.val i.val.property i.property⟩
  rw [@Nat.card_of_isEmpty _ this] at h
  exact Nat.modEq_zero_iff_dvd.mp h

/-- An order dividing p cannot move a label into or out of the high layer. -/
theorem layer_mul {x u : X} (hx : InLayer p b x) (hu : u^p = 1) :
    InLayer p b (x*u) := by
  have he (k : ℕ) : u ^ (p ^ (k+1)) = 1 :=
    by rw [pow_succ', pow_mul, hu, one_pow]
  unfold InLayer
  rw [mul_pow, mul_pow, he (b+1), he b, mul_one, mul_one]
  exact hx

/-- Multiplying by a label of exact order p^(b+2) detects the total number
of copies modulo p if the original labels are stable under x ↦ x^(1+p). -/
theorem twist (hp : p.Prime) (T : I → I) (ht : T^[p^n] = id)
    (μ : I → X) (hμ : ∀ i, μ (T i) = μ i ^ (1+p))
    {z : X} (hz : InLayer p b z) :
    Nat.card {i // InLayer p b (z * μ i)} ≡ Nat.card I [MOD p] := by
  apply subcount_all_fixed hp T ht
  · intro i hi
    have hm : μ i ^ (p ^ (b+2)) = 1 := by
      have h := hi.1
      rw [mul_pow, hz.1, one_mul] at h
      exact h
    have h1 : (μ i ^ p) ^ (p ^ (b+1)) = 1 := by
      rw [← pow_mul, mul_comm, ← pow_succ]
      exact hm
    have h2 : (μ i ^ p) ^ (p ^ (b+2)) = 1 := by
      rw [pow_succ p (b+1), pow_mul, h1, one_pow]
    change InLayer p b (z * μ (T i))
    rw [hμ, pow_add, pow_one, ← mul_assoc]
    unfold InLayer
    rw [mul_pow (z * μ i), mul_pow (z * μ i), h1, h2, mul_one, mul_one]
    exact hi
  · intro i hi
    have h := hμ i
    rw [hi, pow_add, pow_one] at h
    have hu : μ i ^ p = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
    exact layer_mul hz hu

/-- Stability under the automorphism fixing the preceding layer forces a
multiple of p copies in the selected layer. -/
theorem fixed_layer (hp : p.Prime) (T : I → I) (ht : T^[p^n] = id)
    (μ : I → X) (hμ : ∀ i, μ (T i) = μ i ^ (1 + p^(b+1))) :
    p ∣ Nat.card {i // InLayer p b (μ i)} := by
  apply subcount_no_fixed hp T ht
  · intro i hi
    have ht' : (μ i ^ (p^(b+1))) ^ p = 1 := by
      rw [← pow_mul, ← pow_succ]
      exact hi.1
    change InLayer p b (μ (T i))
    rw [hμ, pow_add, pow_one]
    exact layer_mul hi ht'
  · intro i hi hi'
    have h := hμ i
    rw [hi', pow_add, pow_one] at h
    exact hi.2 (mul_left_cancel (h.symm.trans (mul_one _).symm))

/-- A nontrivial translation of order p gives no contribution modulo p.
This is the counting part for a proper intersection in Mackey's formula. -/
theorem translation (hp : p.Prime) (T : I → I) (ht : T^[p^n] = id)
    (μ : I → X) {u : X} (hu : u^p = 1) (hne : u ≠ 1) (hμ : ∀ i, μ (T i) = μ i * u) :
    p ∣ Nat.card {i // InLayer p b (μ i)} := by
  apply subcount_no_fixed hp T ht
  · intro i hi
    rw [hμ]
    exact layer_mul hi hu
  · intro i _ hi
    have h := hμ i
    rw [hi] at h
    exact hne (mul_left_cancel (h.symm.trans (mul_one _).symm))

#print axioms twist
#print axioms fixed_layer
#print axioms translation

end NavarroTiepCharacterFieldsConjecture.LocalCounts