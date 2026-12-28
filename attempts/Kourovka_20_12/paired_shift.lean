/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import weighted_moves

/-!
# Kourovka 20.12. Two moves to a common node and a change of shift
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}

omit [DecidableEq G] in
theorem paired_shift (comm : AbelianInside H) (hf : f ∈ M) (wf : f.2 ∈ H)
    (hc : c ∈ A) (hd : d ∈ A) (hi : i ∈ H) (hj : j ∈ H) (ne : i ≠ j)
    (l : f.1*c = i*(e.1*a)) (r : f.1*d = j*(e.1*b))
    (balanced : f.2*i*j = e.2) : BalancedMoves A H M e a b := by
  refine ⟨f.2*i^2,f.2*j^2,⟨f,hf,c,hc,i,hi,l,rfl⟩,⟨f,hf,d,hd,j,hj,r,rfl⟩,?_,?_⟩
  · rw [← balanced,pow_two,← mul_assoc]
    exact fun z => ne (mul_left_cancel z)
  have co : Commute f.2 i := comm _ wf _ hi
  have co' : Commute (f.2*i) j := comm _ (H.mul_mem wf hi) _ hj
  rw [← balanced,← pow_two,co'.mul_pow,co.mul_pow,pow_two f.2]
  rw [mul_assoc f.2 (i^2),← mul_assoc (i^2),comm _ (H.pow_mem hi 2) _ wf]
  simp only [mul_assoc]

omit [DecidableEq G] in
theorem inverse_moves (comm : AbelianInside H) (he : e ∈ M) (we : e.2 ∈ H)
    (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
    (hi : e.1*(b*a⁻¹)*e.1⁻¹ ∈ H)
    (no : ∀ i ∈ H, i ≠ 1 → i^2 ≠ 1) : BalancedMoves A H M e a b := by
  let i := e.1*(b*a⁻¹)*e.1⁻¹
  have ni : i ≠ 1 := by
    intro h
    have eq : i*(e.1*a) = e.1*b := by unfold i; group
    rw [h,one_mul] at eq
    exact ab (mul_left_cancel eq)
  have diff : i ≠ i⁻¹ := fun h => no i hi ni (by rw [pow_two,← eq_inv_iff_mul_eq_one]; exact h)
  apply paired_shift comm he we hb ha hi (H.inv_mem hi) diff
  · group
  · group
  exact mul_inv_cancel_right _ _

/-- The two types of nodes differ in their left multiplier.
The element y need not centralize the subgroup. -/
def twoShifts (E : Finset G) (y : G) : Finset (G × G) :=
  (E.image fun t => (1,y*t*y⁻¹)) ∪ (E.image fun t => (y⁻¹,y^2*t))

theorem first_shift (ht : t ∈ E) : (1,y*t*y⁻¹) ∈ twoShifts E y :=
  mem_union_left _ (mem_image.mpr ⟨t,ht,rfl⟩)

theorem second_shift (ht : t ∈ E) : (y⁻¹,y^2*t) ∈ twoShifts E y :=
  mem_union_right _ (mem_image.mpr ⟨t,ht,rfl⟩)

theorem shift_cases (he : e ∈ twoShifts E y) :
    ∃ t ∈ E, e = (1,y*t*y⁻¹) ∨ e = (y⁻¹,y^2*t) := by
  rcases mem_union.mp he with h|h <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  · exact ⟨t,ht,.inl rfl⟩
  exact ⟨t,ht,.inr rfl⟩

structure AbelianPlusOne (H : Subgroup G) (E : Finset G) (y : G) : Prop where
  comm : AbelianInside H
  inside : ∀ a ∈ E, a ∈ H
  square : y^2 ∈ H
  forward : ∀ a ∈ E, y*a*y⁻¹ ∈ H

theorem AbelianPlusOne.weights (d : AbelianPlusOne H E y) (e : G × G) (he : e ∈ twoShifts E y) :
    e.2 ∈ H := by
  obtain ⟨t,ht,rfl|rfl⟩ := shift_cases he
  · exact d.forward t ht
  exact H.mul_mem d.square (d.inside t ht)

omit [DecidableEq G] in
theorem AbelianPlusOne.backward (d : AbelianPlusOne H E y) (ha : a ∈ E) : y⁻¹*a*y ∈ H := by
  have eq : y⁻¹*a*y = (y^2)⁻¹*(y*a*y⁻¹)*y^2 := by group
  rw [eq]
  exact H.mul_mem (H.mul_mem (H.inv_mem d.square) (d.forward a ha)) d.square

theorem AbelianPlusOne.inverted (d : AbelianPlusOne H E y) (he : e ∈ twoShifts E y)
    (ha : a ∈ E) (hb : b ∈ E) : e.1*(b*a⁻¹)*e.1⁻¹ ∈ H := by
  obtain ⟨t,ht,rfl|rfl⟩ := shift_cases he
  · simpa using H.mul_mem (d.inside b hb) (H.inv_mem (d.inside a ha))
  change y⁻¹*(b*a⁻¹)*(y⁻¹)⁻¹ ∈ H
  rw [show y⁻¹*(b*a⁻¹)*(y⁻¹)⁻¹ = (y⁻¹*b*y)*(y⁻¹*a*y)⁻¹ by group]
  exact H.mul_mem (d.backward hb) (H.inv_mem (d.backward ha))

#print axioms paired_shift
#print axioms inverse_moves
#print axioms first_shift
#print axioms second_shift
#print axioms shift_cases
#print axioms AbelianPlusOne.weights
#print axioms AbelianPlusOne.backward
#print axioms AbelianPlusOne.inverted

end Kourovka.«20.12»
