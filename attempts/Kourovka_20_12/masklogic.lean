/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import packing

/-!
# Kourovka 20.12. Positive covering clauses and forbidden simultaneous contacts
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {P : ℕ → Prop} {m n i j k x y : ℕ} {s t : List ℕ}

/-- Represent a conjunction of positive atoms by the positions of set bits. -/
def AllOn (P : ℕ → Prop) (m : ℕ) := ∀ i, m.testBit i = true → P i
def MaskBan (P : ℕ → Prop) (m : ℕ) := ¬ AllOn P m
def AnyOn (P : ℕ → Prop) (s : List ℕ) := ∃ i ∈ s, P i

def withinMask (m n : ℕ) : Bool := m &&& n == m

theorem AllOn.submask (h : AllOn P n) (k : withinMask m n = true) : AllOn P m := by
  intro i hi
  have e := congrArg (fun v : ℕ => v.testBit i) (of_decide_eq_true
    (show decide (m &&& n = m) = true by simpa [withinMask] using k))
  apply h
  simpa [Nat.testBit_and,hi] using e

theorem AllOn.join (h : AllOn P m) (k : AllOn P n) : AllOn P (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (h _) (k _)

theorem AllOn.left (h : AllOn P (m ||| n)) : AllOn P m := by
  intro i hi
  exact h i (by rw [Nat.testBit_or,hi];rfl)

theorem AllOn.right (h : AllOn P (m ||| n)) : AllOn P n := by
  intro i hi
  exact h i (by simp [Nat.testBit_or,hi])

theorem AllOn.unit_iff : AllOn P (2^i) ↔ P i := by
  simp [AllOn,Nat.testBit_two_pow]

theorem AllOn.zero (P : ℕ → Prop) : AllOn P 0 := by simp [AllOn]

theorem AllOn.add (h : AllOn P m) (k : P i) : AllOn P (m ||| 2^i) :=
  h.join (unit_iff.mpr k)

theorem MaskBan.learn (ha : AnyOn P s)
    (cover : ∀ i ∈ s, ∃ v, MaskBan P v ∧ withinMask v (m ||| 2^i) = true) : MaskBan P m := by
  intro h
  obtain ⟨u,hu,k⟩ := ha
  obtain ⟨v,hv,e⟩ := cover u hu
  exact hv ((h.add k).submask e)

#print axioms AllOn.submask
#print axioms AllOn.join
#print axioms AllOn.left
#print axioms AllOn.right
#print axioms AllOn.unit_iff
#print axioms AllOn.zero
#print axioms AllOn.add
#print axioms MaskBan.learn

end Kourovka.«20.12»
