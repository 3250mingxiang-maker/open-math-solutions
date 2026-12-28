/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import conjugate_bound

/-!
# Kourovka 20.12. Ascending abelian rows and the obstruction for any three first entries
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
theorem ascending_test (comm : AbelianInside H)
    (inside : ∀ a ∈ A, a ≠ y → a ∈ H)
    (stable : ∀ a ∈ H, y⁻¹*a*y ∈ H) (n : ℕ) : RowTest A 1 y n := by
  intro a ha ay b hb by' i le
  clear le
  have sub : rowConj 1 y b i ∈ H := by
    induction i with
    | zero => simpa [rowConj] using inside b hb by'
    | succ i ih =>
      rw [← rowConj_step]
      simpa using stable _ ih
  exact comm _ (by simpa using inside a ha ay) _ sub

theorem ascending_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (comm : AbelianInside H) (hy : y ∈ P 0)
    (inside : ∀ a ∈ P 0, a ≠ y → a ∈ H)
    (stable : ∀ a ∈ H, y⁻¹*a*y ∈ H) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g :=
  conjugate_front h2 h P ne hy (ascending_test comm inside stable _)

omit [DecidableEq G] in
theorem unpack_three (h : ∃ g, ∃! a : Fin 3 → G,
    (∀ i, a i ∈ (![A,B,C] : Fin 3 → Finset G) i) ∧ (List.ofFn a).prod = g) :
    Triple A B C := by
  obtain ⟨g,a,⟨hm,hg⟩,hu⟩ := h
  refine ⟨a 0,hm 0,a 1,hm 1,a 2,hm 2,?_⟩
  intro x hx y hy z hz e
  have he : (![x,y,z] : Fin 3 → G) = a := by
    apply hu
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    rw [← hg]
    simpa [List.ofFn_succ,mul_assoc] using e
  exact ⟨congrFun he 0,congrFun he 1,congrFun he 2⟩

theorem conjugate_triple (h2 : HasUniqueNProd 2 G) (hy : y ∈ A)
    (hb : B.Nonempty) (hc : C.Nonempty) (test : RowTest A x y (#B-1)) :
    Triple A B C := by
  apply unpack_three
  refine conjugate_front (n := 1) h2 h2 ![A,B,C] ?_ hy test
  intro i
  fin_cases i
  · exact ⟨y,hy⟩
  · exact hb
  exact hc

theorem row_test_three (h : ∀ i : ℕ, 0 < i → i ≤ n →
    Commute (z*x⁻¹) (rowConj x y z i)) : RowTest {x,y,z} x y n := by
  intro a ha ay b hb by' i hi
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|e|rfl
  · simp [rowConj]
  · exact (ay e).elim
  rcases hb with rfl|e|rfl
  · simp [rowConj]
  · exact (by' e).elim
  by_cases e : i = 0
  · simp [rowConj,e]
  exact h i (by omega) hi

theorem bad_conjugates (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple {x,y,z} B C)
    (hb : B.Nonempty) (hc : C.Nonempty) :
    ∃ i : ℕ, 1 ≤ i ∧ i < #B ∧ ¬ Commute (z*x⁻¹) (rowConj x y z i) := by
  by_contra! h
  exact bad (conjugate_triple h2 (by simp : y ∈ ({x,y,z} : Finset G)) hb hc
    (row_test_three (fun i hi le => h i hi (by omega))))

#print axioms ascending_test
#print axioms ascending_front
#print axioms unpack_three
#print axioms conjugate_triple
#print axioms row_test_three
#print axioms bad_conjugates

end Kourovka.«20.12»
