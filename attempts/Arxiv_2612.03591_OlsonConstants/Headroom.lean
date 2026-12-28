/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Orient
public import SmallValues

/-!
# How many of the oriented terms can have height zero?
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : Finset G} {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ}

def KernelBounds (h a : ℕ) : Prop :=
  2*a ≤ h ∧ a*a ≤ 5*h ∧ (h ≤ 47 → smallValue a ≤ h)

theorem headroom (ha : IsZeroSumFree A) (align : Oriented A p f) :
    KernelBounds (Nat.card p.ker) (zeros A f) := by
  let L := p.ker
  let : Fintype L := Fintype.ofFinite L
  let I := A.filter (fun i => (f i).2 = 0)
  have hf : IsZeroSumFree I := fun _ h => ha _ (h.trans (filter_subset _ _))
  have sub : (I : Set G) ⊆ L := by
    intro i hi
    obtain ⟨h,hz⟩ := mem_filter.mp hi
    change p i = 0
    rw [← align.2.2.1 i h hz,align.1 i h,hz,Int.cast_zero]
  obtain ⟨B,he,hb,_,_⟩ := restrict_to L sub hf
  have hcard : Fintype.card L = Nat.card p.ker := Nat.card_eq_fintype_card.symm
  have cap := kernel_size hb
  rw [hcard,he] at cap
  exact cap

#print axioms headroom

end Arxiv.«2612.03591».Threshold
