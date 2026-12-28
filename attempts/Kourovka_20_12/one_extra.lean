/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import paired_shift
public import weighted_arity

/-!
# Kourovka 20.12. One letter outside a commuting part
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

theorem AbelianPlusOne.first_pair (d : AbelianPlusOne H E y) (h2 : HasUniqueNProd 2 G)
    (ht : t ∈ E) (ha : a ∈ E) (ne : a ≠ y) :
    BalancedMoves (insert y E) H (twoShifts E y) (1,y*t*y⁻¹) a y := by
  have l := H.inv_mem (d.inside a ha)
  have r : y⁻¹*t*y⁻¹ ∈ H := by
    rw [show y⁻¹*t*y⁻¹ = (y^2)⁻¹*(y*t*y⁻¹) by group]
    exact H.mul_mem (H.inv_mem d.square) (d.forward t ht)
  by_cases diff : a⁻¹ ≠ y⁻¹*t*y⁻¹
  · refine paired_shift d.comm (second_shift ha) (d.weights _ (second_shift ha))
      (mem_insert_self y E) (mem_insert_of_mem ht) l r diff ?_ ?_ ?_ <;> dsimp <;> group
  have ex : t = y*a⁻¹*y := by
    push Not at diff
    rw [diff]
    group
  have ta : t ≠ a := by
    intro eq
    apply positive_power_ne h2 (show y*a⁻¹ ≠ 1 from fun e => ne (mul_inv_eq_one.mp e).symm)
      (m := 2) (by decide)
    rw [pow_two,← mul_assoc,← ex,eq,mul_inv_cancel]
  have mem := H.mul_mem (d.inside t ht) l
  have neq : t*a⁻¹ ≠ 1 := fun e => ta (mul_inv_eq_one.mp e)
  refine paired_shift d.comm (first_shift ha) (d.weights _ (first_shift ha))
    (mem_insert_of_mem ht) (mem_insert_self y E) mem H.one_mem neq ?_ ?_ ?_
  · dsimp; group
  · dsimp; group
  dsimp
  rw [ex]
  group

theorem AbelianPlusOne.second_pair (d : AbelianPlusOne H E y) (h2 : HasUniqueNProd 2 G)
    (ht : t ∈ E) (ha : a ∈ E) (ne : a ≠ y) :
    BalancedMoves (insert y E) H (twoShifts E y) (y⁻¹,y^2*t) a y := by
  have l : y*a⁻¹*y ∈ H := by
    rw [show y*a⁻¹*y = (y*a*y⁻¹)⁻¹*y^2 by group]
    exact H.mul_mem (H.inv_mem (d.forward a ha)) d.square
  have r := d.inside t ht
  by_cases diff : y*a⁻¹*y ≠ t
  · refine paired_shift d.comm (first_shift ha) (d.weights _ (first_shift ha))
      (mem_insert_self y E) (mem_insert_of_mem ht) l r diff ?_ ?_ ?_ <;> dsimp <;> simp only [pow_two,one_mul] <;> group
  have ex : t = y*a⁻¹*y := (not_ne_iff.mp diff).symm
  have at' : a ≠ t := by
    intro eq
    apply positive_power_ne h2 (show y*a⁻¹ ≠ 1 from fun e => ne (mul_inv_eq_one.mp e).symm)
      (m := 2) (by decide)
    rw [pow_two,← mul_assoc,← ex,← eq,mul_inv_cancel]
  have mem := H.mul_mem (H.inv_mem (d.inside a ha)) r
  have neq : a⁻¹*t ≠ 1 := fun e => at' (inv_mul_eq_one.mp e)
  refine paired_shift d.comm (second_shift ha) (d.weights _ (second_shift ha))
    (mem_insert_of_mem ht) (mem_insert_self y E) mem H.one_mem neq ?_ ?_ ?_
  · dsimp
    rw [ex]
    group
  · dsimp; group
  dsimp; group

theorem AbelianPlusOne.weighted (d : AbelianPlusOne H E y) (h2 : HasUniqueNProd 2 G)
    (ne : E.Nonempty) : WeightedFront (insert y E) H (twoShifts E y) := by
  obtain ⟨i,hi⟩ := ne
  refine ⟨d.comm,⟨_,first_shift hi⟩,d.weights,?_⟩
  intro e he a ma b mb ab
  have cross {u : G} (hu : u ∈ E) (diff : u ≠ y) :
      BalancedMoves (insert y E) H (twoShifts E y) e u y := by
    obtain ⟨t,ht,rfl|rfl⟩ := shift_cases he
    · exact d.first_pair h2 ht hu diff
    exact d.second_pair h2 ht hu diff
  rcases mem_insert.mp ma with rfl|ha
  · have hb : b ∈ E := (mem_insert.mp mb).resolve_left ab.symm
    exact (cross hb ab.symm).symm d.comm d.weights
  rcases mem_insert.mp mb with rfl|hb
  · exact cross ha ab
  exact inverse_moves d.comm he (d.weights e he) ma mb ab (d.inverted he ha hb)
    (fun _ _ neq => positive_power_ne h2 neq (by decide))

/-- The entry outside the abelian subgroup may be completely arbitrary
subject to normalizing the required letters and squaring into the subgroup. -/
theorem one_extra_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (eq : P 0 = insert y E) (d : AbelianPlusOne H E y) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  by_cases non : E.Nonempty
  · exact weighted_front h2 h P ne (eq.symm ▸ d.weighted h2 non)
  rw [not_nonempty_iff_eq_empty] at non
  apply abelian_coset_front h2 h P ne 1
  simp [eq,non]

#print axioms AbelianPlusOne.first_pair
#print axioms AbelianPlusOne.second_pair
#print axioms AbelianPlusOne.weighted
#print axioms one_extra_front

end Kourovka.«20.12»
