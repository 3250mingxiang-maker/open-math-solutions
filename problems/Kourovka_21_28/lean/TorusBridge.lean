import FormalConjecturesUtil

/-!
Referee supplement for Kourovka 21.28. This file proves conditional counting
lemmas, not a construction of PSL2 or the classification of its subgroups.
The mass identity is an explicit hypothesis. Local sufficient tests may
depend on the torus, even when the same element belongs to many tori.
-/

namespace Kourovka.«21.28».Audit
open scoped BigOperators
variable {G : Type} [Group G] [Finite G]

def Avoid (H : Subgroup G) (g : G) : Prop := ∀ x : G, x⁻¹ * g * x ∉ H

omit [Finite G] in
theorem avoid_of_power (H : Subgroup G) (g : G) (n : ℕ)
    (h : Avoid H (g ^ n)) : Avoid H g := by
  intro x hx
  apply h x
  have hx' : (MulAut.conj x⁻¹) g ∈ H := by
    simpa only [MulAut.conj_apply, inv_inv] using hx
  have hp := H.pow_mem hx' n
  rw [← map_pow] at hp
  simpa only [MulAut.conj_apply, inv_inv] using hp

theorem avoidance_mass (H : Subgroup G) (k : G → ℕ) :
    (Nat.card {g : G // Avoid H (g ^ k g)} : ℚ) / Nat.card G ≤
      (Nat.card {g : G // Avoid H g} : ℚ) / Nat.card G := by
  let f : {g : G // Avoid H (g ^ k g)} → {g : G // Avoid H g} :=
    fun g => ⟨g.1, avoid_of_power H _ _ g.2⟩
  have hi : Function.Injective f := by
    intro a b h
    have h' : (f a).val = (f b).val := congrArg Subtype.val h
    exact Subtype.ext h'
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective f hi

theorem torus_lower_bound {ι : Type} [Fintype ι] (H : Subgroup G)
    (k : G → ℕ) (T : ι → Type) [∀ i, Finite (T i)] (x : ∀ i, T i → G)
    (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (P : ∀ i, T i → Prop) (safe : ∀ i a, P i a → Avoid H (x i a))
    (avg : (∑ i, w i * ((Nat.card {a : T i // Avoid H (x i a)} : ℚ) / Nat.card (T i))) =
      (Nat.card {g : G // Avoid H (g ^ k g)} : ℚ) / Nat.card G) :
    (∑ i, w i * ((Nat.card {a : T i // P i a} : ℚ) / Nat.card (T i))) ≤
      (Nat.card {g : G // Avoid H g} : ℚ) / Nat.card G := by
  apply le_trans _ (avoidance_mass H k)
  rw [← avg]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  let f : {a : T i // P i a} → {a : T i // Avoid H (x i a)} :=
    fun a => ⟨a.1, safe i a.1 a.2⟩
  have hi : Function.Injective f := by
    intro a b h
    have h' : (f a).val = (f b).val := congrArg Subtype.val h
    exact Subtype.ext h'
  exact_mod_cast Nat.card_le_card_of_injective f hi

/-- One torus of weight 1/2, with at most a third of its points admissible. -/
theorem psl2_subfield (t b : ℚ) (ht : 0 < t) (hb : 3*b ≤ t) :
    (89 : ℚ)/325 ≤ (1-b/t)/2 := by
  have h : b/t ≤ 1/3 := by
    rw [div_le_iff₀ ht]
    linarith
  linarith

/-- The split and nonsplit projective tori. b,c count surviving coordinates
including the identity on each torus. The total budget is 2 + φ(2)+φ(3)+φ(5). -/
theorem psl2_A5 (t u b c : ℚ) (ht : 7 ≤ t) (hu : t ≤ u)
    (hc : 0 ≤ c) (hbc : b+c ≤ 9) :
    (89 : ℚ)/325 ≤ (1-b/t)/2 + (1-c/u)/2 := by
  have hp : 0 < t := by linarith
  have h : c/u ≤ c/t := div_le_div_of_nonneg_left hc hp hu
  have h' : b/t + c/t ≤ 9/7 := by
    rw [← add_div, div_le_iff₀ hp]
    linarith
  linarith

theorem psl2_eleven : (89 : ℚ)/325 ≤ 1/6 + 2/11 := by norm_num

#print axioms avoid_of_power
#print axioms avoidance_mass
#print axioms torus_lower_bound
#print axioms psl2_subfield
#print axioms psl2_A5
#print axioms psl2_eleven
end Kourovka.«21.28».Audit

