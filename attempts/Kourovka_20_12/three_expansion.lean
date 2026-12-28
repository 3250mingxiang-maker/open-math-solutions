/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import tree_cases
public import active_growth

/-!
# Kourovka 20.12. Expansion by the first factor from the incidence of three edges
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

variable {d : MarkTable} {U : Finset G}

def chosenRows (s : Fin 3 → Bool) : Finset (Fin 3) :=
  univ.filter fun i => s i = true

def touchedCols (d : MarkTable) (s : Fin 3 → Bool) : Finset (Fin 4) :=
  univ.filter fun j => ∃ q i, s q = true ∧ i ≠ q ∧ d q i = j

abbrev Spreads (d : MarkTable) :=
  ∀ x y z : Bool, 4 * #(chosenRows ![x,y,z]) ≤ 3 * #(touchedCols d ![x,y,z])

set_option maxRecDepth 8000 in
theorem tree_spread : Spreads treeOne ∧ Spreads treeTwo ∧ Spreads treeThree ∧
    Spreads treeStar ∧ Spreads treeFive := by decide +kernel

theorem MiddleTree.incidence (h : MiddleTree d) (s : Fin 3 → Bool) :
    4 * #(chosenRows s) ≤ 3 * #(touchedCols d s) := by
  have hs : Spreads d := by
    obtain ⟨e,f,g,i,j⟩ := tree_spread
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact e
    · exact f
    · exact g
    · exact i
    exact j
  have equal : ![s 0,s 1,s 2] = s := by funext i; fin_cases i <;> rfl
  have bound := hs (s 0) (s 1) (s 2)
  rw [equal] at bound
  exact bound

theorem ExactMarks.incidence (H : ExactMarks A B C a b p d) (tree : MiddleTree d)
    (sub : U ⊆ markSet p) : 4 * #U ≤ 3 * #(incident A B U) := by
  let s := fun q => decide (p q ∈ U)
  have eq : (chosenRows s).image p = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      simpa [chosenRows,s] using hi
    intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨i,by simp [chosenRows,s,hx],rfl⟩
  have size : #(chosenRows s) = #U := by
    rw [← card_image_of_injective _ H.distinct,eq]
  have small : (touchedCols d s).image b ⊆ incident A B U := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨q,i,hq,ne,rfl⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨H.mid _,a i,H.row _,by rw [H.mark q i ne];simpa [s] using hq⟩
  have bound := card_le_card small
  rw [card_image_of_injective _ H.middle.inj] at bound
  rw [← size]
  exact (tree.incidence s).trans (Nat.mul_le_mul_left _ bound)

/-- The last nonempty deletion contributes a uniform additive term. -/
theorem expansion_34 (h2 : HasUniqueNProd 2 G) (bad : ¬ Triple A B C)
    (ca : #A = 3) (cb : #B = 4) (hc : C.Nonempty) (hx : X.Nonempty) :
    4 * #X + 3 ≤ 3 * #(X*A) := by
  obtain ⟨a,b,p,d,H,tree⟩ := classify_34 h2 bad ca cb hc
  have ha : A.Nonempty := ⟨_,H.row 0⟩
  have hb : B.Nonempty := ⟨_,H.mid 0⟩
  apply incidence_growth (B := B) h2 ha 4 3 3 _ hx
  intro Y hy
  obtain ⟨g,hg,c,mem,u⟩ := (two_iff.mp h2).uniqueMul_of_nonempty (hy.mul (ha.mul hb)) hc
  have sub := source_subset H.restrict mem u
  refine ⟨g,hg,H.incidence tree sub,?_⟩
  have size : #(markSet p) = 3 := by
    rw [markSet,card_image_of_injective _ H.distinct]
    simp
  have bound := card_le_card sub
  omega

#print axioms tree_spread
#print axioms MiddleTree.incidence
#print axioms ExactMarks.incidence
#print axioms expansion_34

end Kourovka.«20.12»
