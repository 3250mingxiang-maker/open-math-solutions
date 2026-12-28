/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import squaredata

/-!
# Kourovka 20.12. The nine prefix labels and fourteen labels over a pair
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

def indexPairs (n : ℕ) :=
  (List.range n).flatMap (fun i => (List.range i).map (fun j => [i,j]))

def labelAt (T : List Alphabet) (i : ℕ) := T[i]?.getD 1

omit [DecidableEq G] in
theorem labels_faithful {T : List Alphabet} {codes : List ℕ}
    (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (test : verifyCaps (labelAt T) (indexPairs T.length) codes = true) :
    FaithfulOn f T := by
  have no {i j : ℕ} (hi : i < T.length) (hj : j < i)
      (e : f (labelAt T i) = f (labelAt T j)) : False := by
    have both : Together (fun k => f (labelAt T k) = f (labelAt T j)) [i,j] := by
      simp [Together,e]
    exact verifyCaps_sound h2 d test [i,j] (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩) both
  intro a b ha hb e
  obtain ⟨i,hi,k⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,l⟩ := List.mem_iff_getElem.mp hb
  have ai : labelAt T i = a := by simp [labelAt,hi,k]
  have bj : labelAt T j = b := by simp [labelAt,hj,l]
  rw [← ai,← bj] at e ⊢
  rcases lt_trichotomy i j with h|h|h
  · exact (no hj h e.symm).elim
  · rw [h]
  exact (no hi h e).elim

def squareU := (wx⁻¹*wy)^2
def squareRows := alphabetA wy squareU
def squarePrefix := squareRows * alphabetB
def squareGrid := squarePrefix * {1,wd}
def squareOnes : Finset Alphabet :=
  squareGrid \ {1,wd,wx,wx⁻¹*wy,squareU,squareU*wx}

set_option maxHeartbeats 8000000 in
theorem square_exact :
    ExactChart squareLabels squareRows alphabetB {1,wd} squareGrid squareOnes ∧
    #squareOnes = 8 ∧ #squarePrefix = 9 ∧ #squareGrid = 14 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem square_label_test :
    verifyCaps (labelAt squareLabels) (indexPairs squareLabels.length) squareSeparators = true := by
  decide +kernel

theorem square_chart (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy)) (a : G) :
    LocalChart f {1,(f wx)⁻¹,f squareU,f squareU*(f wy)⁻¹} {1,f wx,f wy}
      {a,(f wy)⁻¹*f wx*a} a squareGrid squareOnes := by
  have h := square_exact.1.chart (labels_faithful h2 d square_label_test) a
  simpa only [squareRows,alphabetA,alphabetB,band,wd,image_insert,image_singleton,
    map_mul,map_inv,map_one,one_mul] using h

#print axioms labels_faithful
#print axioms square_exact
#print axioms square_label_test
#print axioms square_chart

end Kourovka.«20.12»
