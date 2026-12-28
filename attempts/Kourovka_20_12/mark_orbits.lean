/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import theta_tables

/-!
# Kourovka 20.12. Classifying the three marked edges on four letters
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise


def crossedTable : MarkTable := ![![0,2,1], ![2,0,0], ![1,0,0]]
def squareTable : MarkTable := ![![0,1,2], ![2,0,0], ![1,0,0]]

def markShape (t : Fin 7) : MarkTable :=
  ![treeOne,treeTwo,treeThree,treeStar,treeFive,crossedTable,squareTable] t

def permRow (r : Fin 6) : Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]] r

def swapRows (r : Fin 6) (d : MarkTable) : MarkTable :=
  fun q i => d (permRow r q) (permRow r i)

def fourthLetter (x y z : Fin 4) : Fin 4 :=
  ⟨(6 - (x.val+y.val+z.val)) % 4,by omega⟩

/-- Recover the actual letter of each color from one of its occurrences.
For triangles the last letter is unused. -/
def colors (t : Fin 7) (d : MarkTable) : Fin 4 → Fin 4 :=
  if t.val < 2 then ![d 2 0,d 2 1,d 1 2,d 0 2]
  else if t.val < 4 then ![d 2 0,d 2 1,d 1 2,d 0 1]
  else if t.val = 4 then ![d 2 0,d 2 1,d 1 0,d 0 2]
  else ![d 2 1,d 2 0,d 1 0,fourthLetter (d 2 1) (d 2 0) (d 1 0)]

abbrev Recognizes (d : MarkTable) (t : Fin 7) :=
  (∀ q i, i ≠ q → colors t d (markShape t q i) = d q i) ∧
    ∀ i j, colors t d i = colors t d j → i = j

def normalSix (u v w z : Fin 4) : MarkTable := ![![0,w,z],![u,0,v],![0,1,0]]

/-- Row and edge entries are distinct. No two edges are reversals at
their common row. The first edge has colors zero and one. -/
abbrev AdmissibleSix (u v w z : Fin 4) :=
  u ≠ v ∧ w ≠ z ∧ u ≠ 0 ∧ w ≠ 1 ∧ v ≠ z ∧
    ¬(0 = v ∧ 1 = u) ∧ ¬(1 = z ∧ 0 = w) ∧ ¬(v = w ∧ u = z)

theorem permRow_inj : ∀ r i j, permRow r i = permRow r j → i = j := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem seven_shapes : ∀ u v w z, AdmissibleSix u v w z →
    ∃ r t, Recognizes (swapRows r (normalSix u v w z)) t := by decide +kernel

#print axioms permRow_inj
#print axioms seven_shapes

end Kourovka.«20.12»
