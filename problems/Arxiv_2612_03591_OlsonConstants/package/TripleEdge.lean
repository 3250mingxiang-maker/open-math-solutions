/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import HeadStart
public import Starters

/-!
# Reaching the third height on a single level
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

def lowerTriple (h L n B : ℕ) : ℕ :=
  if L = 1 ∧ 3 < B ∧ h+6+2*(B-4) ≤ 2*n then 3 else B

theorem lower_triple (box : Strip p A E f h L) (low : n ≤ E.card)
    (start : Covers p A f B (weight A f-B)) :
    Covers p A f (lowerTriple h L n B) (weight A f-lowerTriple h L n B) := by
  unfold lowerTriple
  split
  case isFalse => exact start
  rename_i test
  obtain ⟨rfl,big,fit⟩ := test
  let r := B-4
  have high : B-4 ≤ highWeight h n r := by
    unfold highWeight
    have := Nat.mul_le_mul_left r (Nat.le_add_left 1 ((n-r)/h))
    simpa [r] using this
  have fill : Covers p A f 3 (3+highWeight h n r) := by
    refine with_shifts box low (by unfold r; omega) (Or.inr (by simp)) ?_
    intro R sub size
    have sa := (show E \ R ⊆ E from sdiff_subset).trans box.part
    have val (i : G) (hi : i ∈ E \ R) : (f i).2 = 1 := by
      have a := box.hi i (sa hi)
      have b := box.tall _ (mem_sdiff.mp hi).1
      omega
    have num : Nat.card p.ker+6 ≤ 2*(E \ R).card := by
      rw [← box.size,card_sdiff_of_subset sub]
      unfold r at size
      omega
    simpa using triple_cover box.onto (fun i hi => box.diagram i (sa hi))
      (rect_inj box sa) val num
  simpa using mend box.diagram start fill (by omega)

#print axioms lower_triple

end Arxiv.«2612.03591».Threshold
