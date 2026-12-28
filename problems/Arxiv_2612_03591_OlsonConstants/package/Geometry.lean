/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Window
public import Headroom
public import Settlement

/-!
# Separating the local inputs from the induction on set size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Moment Coverage

/-- The progression conclusion needed from the moment and lift argument.
    The surjection can have a nonsplit kernel. -/
def ShortProgressions : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (C Z : Finset G), Window m C Z →
    ∃ (q : ℕ) (p : G →+ ZMod q) (L : ℕ),
      0 < q ∧ Function.Surjective p ∧ 1 ≤ L ∧ 10*L*Nat.card p.ker < 13*C.card ∧
      ∀ i ∈ C, |signedPhase p i| ≤ (L : ℤ)

def Fee (h a c : ℕ) (B : ℤ) : ℤ :=
  (4*B-2)*h-((h : ℤ)-2*a)*c+(a : ℤ)*(h-(a : ℤ))

/-- The two size regimes for the interval endpoint. -/
def EndpointSize (h c : ℕ) (B : ℤ) : Prop :=
  1 ≤ B ∧
  (h < 64 → 10*(2*B-1)*h ≤ 52*(c : ℤ)) ∧
  (64 ≤ h → 100*(2*B-1) ≤ 17*(c : ℤ))

/-- A local covering statement. Only the remaining set C is given. -/
def IntervalSeeds : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q : ℕ) [NeZero q] (p : G →+ ZMod q) (C : Finset G) (f : G → G × ℤ)
    (L : ℕ), 720 ≤ C.card → IsZeroSumFree C → Function.Surjective p →
    Oriented C p f → 1 ≤ L → 10*L*Nat.card p.ker < 13*C.card →
    (∀ i ∈ C, (f i).2 ≤ (L : ℤ)) → KernelBounds (Nat.card p.ker) (zeros C f) →
    ∃ B, EndpointSize (Nat.card p.ker) C.card B ∧ Covers p C f B (weight C f-B)

/-- The endpoint implication for a single oriented set after restoration. -/
def TightEnds : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q : ℕ) [NeZero q] (p : G →+ ZMod q) (A : Finset G) (f : G → G × ℤ)
    (c : ℕ) (B : ℤ), 1000 ≤ A.card → 720 ≤ c → c ≤ A.card →
    IsZeroSumFree A → Critical A → Function.Surjective p → Oriented A p f →
    10*Nat.card p.ker < 13*c → KernelBounds (Nat.card p.ker) (zeros A f) →
    EndpointSize (Nat.card p.ker) c B → Covers p A f B (weight A f-B) →
    Saturated p A f

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A C : Finset G} {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ}

omit [Fintype G] in
theorem orient_subset (h : C ⊆ A) (align : Oriented A p f) :
    ∃ g, Oriented C p g ∧ ∀ i ∈ C, g i = f i := by
  obtain ⟨hp,nn,hz,R,_,eq⟩ := align
  let g := fun i => (signed (C ∩ R) id i,(f i).2)
  have same (i : G) (hi : i ∈ C) : g i = f i := by
    have he : (f i).1 = signed R id i := congrFun eq i
    exact Prod.ext (by simp [g,he,signed,hi]) rfl
  refine ⟨g,⟨?_,?_,?_,_,inter_subset_left,rfl⟩,same⟩
  · intro i hi
    rw [same i hi]
    exact hp i (h hi)
  · intro i hi
    rw [same i hi]
    exact nn i (h hi)
  · intro i hi
    rw [same i hi]
    exact hz i (h hi)

#print axioms orient_subset

end Arxiv.«2612.03591».Threshold
