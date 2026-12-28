/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LevelSeed
public import Choices

/-!
# Singles or consecutive pairs from a dense remainder
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

theorem one_or_pair (box : Strip p A E f h L) (sub : D ⊆ E) (dense : L*h < 2*D.card) :
    (∃ i ∈ D, (f i).2 = 1) ∨ (∃ i ∈ D, ∃ j ∈ D, (f j).2 = (f i).2+1) := by
  by_contra! bad
  have cap := count_shift box sub Subset.rfl (-1) (by
    intro i hi
    have := box.tall i (sub hi)
    have := box.hi i (box.part (sub hi))
    have := bad.1 i hi
    omega) (by
      intro i hi j hj eq
      exact bad.2 j hj i hi (by omega))
  omega

theorem finish_singles {S : Finset G} {w : ℕ} {u : ℤ} (box : Strip p A E f h L) (sub : S ⊆ A) (left : A \ S ⊆ E)
    (seed : Covers p S f l u) (eq : weight S f = l+u)
    (pos : 1 ≤ w) (width : (w : ℤ) ≤ u-l+1) (le : l ≤ B)
    (avail : L ≤ w ∨ (L-w)*h < (A \ S).card) :
    Covers p A f B (weight A f-B) := by
  by_cases done : L ≤ w
  · have wt := weight_mono box.nn sub
    exact seed_complete box.diagram sub box.nn seed
      (fun i hi _ => by have := box.hi i hi; omega) (by omega) le
  have exist : ∃ i ∈ A \ S, (f i).2 ≤ w := by
    by_contra! no
    have cap := strip_slots (b := w) (w := L) box left
      (fun i hi => ⟨no i hi,box.hi i (mem_sdiff.mp hi).1⟩)
    omega
  obtain ⟨i,hi,small⟩ := exist
  have tall := box.tall i (left hi)
  obtain ⟨ina,xx⟩ := mem_sdiff.mp hi
  have sa := insert_subset ina sub
  have left' : A \ insert i S ⊆ E := fun a ha => left (mem_sdiff.mpr
    ⟨(mem_sdiff.mp ha).1,fun x => (mem_sdiff.mp ha).2 (mem_insert_of_mem x)⟩)
  have cov := Coverage.extend seed xx (box.diagram _ ina) (by omega)
  apply finish_singles (w := w+1) box sa left' cov (by rw [weight_insert xx,eq]; omega)
    (by omega) (by omega) le
  right
  have := avail.resolve_left done
  rw [card_sdiff_of_subset sub,show L-w=L-(w+1)+1 by omega,Nat.succ_mul] at this
  rw [card_sdiff_of_subset sa,card_insert_of_notMem xx]
  have := box.pos
  omega
termination_by L-w
decreasing_by omega

#print axioms one_or_pair
#print axioms finish_singles

end Arxiv.«2612.03591».Threshold
