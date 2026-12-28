/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import theta_rule

/-!
# Kourovka 20.12. Four explicit free pairs for three rows
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B C X : Finset G} {a p v : Fin 3 → G} {b : Fin 4 → G}
variable {E : Finset (G × Fin 3)} {i j k h r : Fin 3} {x y z g c : G}

/-- The row index of a mark is its missing row. -/
def treeOne : MarkTable := ![![0,0,3], ![1,0,2], ![0,1,0]]
def treeTwo : MarkTable := ![![0,2,3], ![1,0,2], ![0,1,0]]
def treeThree : MarkTable := ![![0,3,0], ![1,0,2], ![0,1,0]]
def treeStar : MarkTable := ![![0,3,1], ![1,0,2], ![0,1,0]]
def treeFive : MarkTable := ![![0,2,3], ![2,0,1], ![0,1,0]]

def planOne : ThetaPlan := ⟨![true,true,false], ![2,2,0], ![0,1,2]⟩
def planTwo : ThetaPlan := ⟨![true,false,true], ![2,0,0], ![0,1,2]⟩
def planThree : ThetaPlan := ⟨![true,true,true], ![2,2,1], ![1,0,2]⟩

def rankOne : MarkRank := ![![0,0,1], ![0,0,1], ![0,0,0], ![0,0,0]]
def rankTwo : MarkRank := ![![0,0,0], ![0,0,0], ![0,0,0], ![1,0,1]]
def rankThree : MarkRank := ![![0,0,1], ![0,0,1], ![0,0,0], ![0,0,1]]

local instance (T : ThetaPlan) (d : MarkTable) (R : MarkRank) (k : ℕ) (q i : Fin 3) :
    Decidable (FromStart T d R k q i) := by
  unfold FromStart
  split <;> infer_instance

set_option maxRecDepth 8000 in
theorem pruneOne : Prunes planOne treeOne rankOne := by decide +kernel

set_option maxRecDepth 8000 in
theorem pruneTwo : Prunes planTwo treeTwo rankTwo := by decide +kernel

set_option maxRecDepth 8000 in
theorem pruneThree : Prunes planThree treeThree rankThree := by decide +kernel

set_option maxRecDepth 8000 in
theorem pruneFive : Prunes planTwo treeFive rankTwo := by decide +kernel

/-- All three arcs are read from the multiplier side to the product side. -/
def EndPair (w : Fin 3 → G) : Prop :=
  freeTwo (w 0 * (w 2)⁻¹) (w 1 * (w 2)⁻¹)

theorem ThreeMarks.free_one (h : ThreeMarks A B C a b p treeOne)
    (h2 : HasUniqueNProd 2 G) (hc : C.Nonempty) :
    freeTwo ((a 0 * (a 2)⁻¹)^2) ((a 1 * (a 2)⁻¹)^2) := by
  have f : freeTwo (a 0 * (a 2)⁻¹ * a 0 * (1 * a 2)⁻¹)
      (a 1 * (a 2)⁻¹ * a 1 * (1 * a 2)⁻¹) := h.free h2 hc pruneOne
  simpa only [pow_two,one_mul,mul_assoc] using f

theorem ThreeMarks.free_two (h : ThreeMarks A B C a b p treeTwo)
    (h2 : HasUniqueNProd 2 G) (hc : C.Nonempty) :
    EndPair ![a 0 * (a 2)⁻¹ * a 0, a 1, a 2 * (a 0)⁻¹ * a 2] := by
  have eq : planTwo.value a = ![a 0 * (a 2)⁻¹ * a 0, a 1, a 2 * (a 0)⁻¹ * a 2] := by
    funext i
    fin_cases i <;> simp [ThetaPlan.value,ThetaPlan.move,ThetaPlan.row,planTwo]
  have f := h.free h2 hc pruneTwo
  rw [eq] at f
  exact f

theorem ThreeMarks.free_three (h : ThreeMarks A B C a b p treeThree)
    (h2 : HasUniqueNProd 2 G) (hc : C.Nonempty) :
    EndPair ![a 0 * (a 2)⁻¹ * a 1, a 1 * (a 2)⁻¹ * a 0, a 2 * (a 1)⁻¹ * a 2] := by
  have eq : planThree.value a = ![a 0 * (a 2)⁻¹ * a 1, a 1 * (a 2)⁻¹ * a 0, a 2 * (a 1)⁻¹ * a 2] := by
    funext i
    fin_cases i <;> simp [ThetaPlan.value,ThetaPlan.move,ThetaPlan.row,planThree]
  have f := h.free h2 hc pruneThree
  rw [eq] at f
  exact f

theorem ThreeMarks.free_five (h : ThreeMarks A B C a b p treeFive)
    (h2 : HasUniqueNProd 2 G) (hc : C.Nonempty) :
    EndPair ![a 0 * (a 2)⁻¹ * a 0, a 1, a 2 * (a 0)⁻¹ * a 2] := by
  have eq : planTwo.value a = ![a 0 * (a 2)⁻¹ * a 0, a 1, a 2 * (a 0)⁻¹ * a 2] := by
    funext i
    fin_cases i <;> simp [ThetaPlan.value,ThetaPlan.move,ThetaPlan.row,planTwo]
  have f := h.free h2 hc pruneFive
  rw [eq] at f
  exact f

#print axioms pruneOne
#print axioms pruneTwo
#print axioms pruneThree
#print axioms pruneFive
#print axioms ThreeMarks.free_one
#print axioms ThreeMarks.free_two
#print axioms ThreeMarks.free_three
#print axioms ThreeMarks.free_five

end Kourovka.«20.12»
