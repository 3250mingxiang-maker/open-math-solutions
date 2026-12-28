/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import triangle_padding
public import star_pair

/-!
# Kourovka 20.12. The five trees and free positive words on short row products
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {d : MarkTable}

def MiddleTree (d : MarkTable) : Prop :=
  d = treeOne ∨ d = treeTwo ∨ d = treeThree ∨ d = treeStar ∨ d = treeFive

theorem classify_34 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty) :
    ∃ a b p d, ExactMarks A B C a b p d ∧ MiddleTree d := by
  obtain ⟨a,b,p,t,h⟩ := seven_candidates h2 bad ca cb hc
  refine ⟨a,b,p,_,h,?_⟩
  fin_cases t
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact (ExactMarks.no_cross h h2 bad hc).elim
  exact (ExactMarks.no_square h h2 bad hc).elim

omit [DecidableEq G] in
theorem PositivePair.conjugate (h : PositivePair x y) (z : G) :
    PositivePair (z*x*z⁻¹) (z*y*z⁻¹) := by
  intro l r eq
  apply h
  apply (MulAut.conj z).injective
  have e : (MulAut.conj z) ∘ (fun i : Bool => if i then y else x) =
      (fun i : Bool => if i then z*y*z⁻¹ else z*x*z⁻¹) := by
    funext i
    cases i <;> rfl
  simp only [map_list_prod,List.map_map,e]
  exact eq

def ShortPositive (A : Finset G) : Prop :=
  ∃ x ∈ (A*A⁻¹)^3, ∃ y ∈ (A*A⁻¹)^3, PositivePair x y

theorem triple_ratio (N : Numbering A a) (i j k l m n : Fin 3) :
    a i * (a j)⁻¹ * a k * (a l)⁻¹ * a m * (a n)⁻¹ ∈ (A*A⁻¹)^3 := by
  have e (s t) := mul_mem_mul (N.mem s) (inv_mem_inv (N.mem t))
  rw [pow_succ,pow_two]
  simpa only [mul_assoc] using mul_mem_mul (mul_mem_mul (e i j) (e k l)) (e m n)

theorem middle_plan_two (N : Numbering A a)
    (F : EndPair ![a 0 * (a 2)⁻¹ * a 0, a 1, a 2 * (a 0)⁻¹ * a 2]) :
    ShortPositive A := by
  change freeTwo (a 0 * (a 2)⁻¹ * a 0 * (a 2 * (a 0)⁻¹ * a 2)⁻¹)
    (a 1 * (a 2 * (a 0)⁻¹ * a 2)⁻¹) at F
  refine ⟨_,?_,_,?_,F.positive⟩
  · simpa only [mul_inv_rev,inv_inv,mul_assoc] using triple_ratio N 0 2 0 2 0 2
  simpa [mul_assoc] using triple_ratio N 1 2 0 2 0 0

theorem ExactMarks.short (H : ExactMarks A B C a b p d) (tree : MiddleTree d)
    (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C) (hc : C.Nonempty) : ShortPositive A := by
  have N := H.outer
  have h := H.toThreeMarks
  rcases tree with rfl|rfl|rfl|rfl|rfl
  · refine ⟨_,?_,_,?_,(h.free_one h2 hc).positive⟩
    · simpa [pow_two,mul_assoc] using triple_ratio N 0 2 0 2 0 0
    simpa [pow_two,mul_assoc] using triple_ratio N 1 2 1 2 0 0
  · exact middle_plan_two N (h.free_two h2 hc)
  · have F := h.free_three h2 hc
    change freeTwo (a 0 * (a 2)⁻¹ * a 1 * (a 2 * (a 1)⁻¹ * a 2)⁻¹)
      (a 1 * (a 2)⁻¹ * a 0 * (a 2 * (a 1)⁻¹ * a 2)⁻¹) at F
    refine ⟨_,?_,_,?_,F.positive⟩
    · simpa only [mul_inv_rev,inv_inv,mul_assoc] using triple_ratio N 0 2 1 2 1 2
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using triple_ratio N 1 2 0 2 1 2
  · have f := (h.star_positive h2 bad hc).conjugate (a 1)
    refine ⟨_,?_,_,?_,f⟩
    · change a 1 * ((a 0)⁻¹ * a 1) * (a 1)⁻¹ ∈ _
      simpa [mul_assoc] using triple_ratio N 1 0 0 0 0 0
    change a 1 * ((a 2)⁻¹ * a 0 * ((a 1)⁻¹ * a 2) * ((a 0)⁻¹ * a 1)) * (a 1)⁻¹ ∈ _
    simpa [mul_assoc] using triple_ratio N 1 2 0 1 2 0
  exact middle_plan_two N (h.free_five h2 hc)

/-- The two generators can be found within three steps, independently
of the size of the third factor and of all the middle letters. -/
theorem free_positive_34 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty) : ShortPositive A := by
  obtain ⟨a,b,p,d,h,tree⟩ := classify_34 h2 bad ca cb hc
  exact h.short tree h2 bad hc

#print axioms classify_34
#print axioms PositivePair.conjugate
#print axioms triple_ratio
#print axioms middle_plan_two
#print axioms ExactMarks.short
#print axioms free_positive_34

end Kourovka.«20.12»
