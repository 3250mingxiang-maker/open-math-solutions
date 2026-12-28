/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Reserved
public import RadiusRun

/-!
# Lowering an endpoint by repeated use of disjoint pairs and shifts
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

def lowerOnce (h L n k r B : ℕ) : ℕ :=
  let J := radiusSum h L (n-r) k
  let M := (k+1)*(L+1)
  if r ≤ n ∧ (L+1)*h+4+4*k ≤ 2*(n-r) ∧
     (r = 0 ∨ L-(n-1)/h ≤ 2*J+1) ∧ B ≤ M+J+highWeight h n r+1
  then M-J else B

def lowerMany (h L n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [],B => B
  | (k,r)::tail,B => lowerMany h L n tail (lowerOnce h L n k r B)

theorem lower_once (box : Strip p A E f h L) (low : n ≤ E.card)
    (start : Covers p A f B (weight A f-B)) (k r : ℕ) :
    Covers p A f (lowerOnce h L n k r B) (weight A f-lowerOnce h L n k r B) := by
  let J := radiusSum h L (n-r) k
  let M := (k+1)*(L+1)
  unfold lowerOnce
  dsimp only
  split
  · rename_i test
    obtain ⟨size,room,gap,reach⟩ := test
    have pass : Covers p A f ((M : ℤ)-J) (M+J+highWeight h n r : ℤ) := by
      apply with_shifts box low size (by unfold J; omega)
      intro R sub small
      have after : n-r ≤ (E \ R).card := by rw [card_sdiff_of_subset sub]; omega
      have seed := radial_cover box sdiff_subset after room
      unfold M J
      push_cast
      exact seed
    have full := mend box.diagram start pass (by unfold M J; omega)
    exact full.restrict (by unfold M J; omega) (by unfold M J; omega)
  exact start

theorem lower_many (box : Strip p A E f h L) (low : n ≤ E.card)
    (start : Covers p A f B (weight A f-B)) (steps : List (ℕ × ℕ)) :
    Covers p A f (lowerMany h L n steps B) (weight A f-lowerMany h L n steps B) := by
  induction steps generalizing B with
  | nil => exact start
  | cons s tail ih => exact ih (lower_once box low start s.1 s.2)

#print axioms lower_once
#print axioms lower_many

end Arxiv.«2612.03591».Threshold
