/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Sixteen
public import Profile

/-!
# Using the verified finite range to limit the kernel size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

def Prefix (top : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G ≤ top → TargetExcluded G

def prefixCap (top h : ℕ) : ℕ :=
  if h ≤ top then min (betterCap h) (candidate h) else betterCap h

theorem prefix_half (top h : ℕ) : 2*prefixCap top h ≤ h := by
  have := better_half (h := h)
  unfold prefixCap
  split <;> omega


variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z d r s e : ℕ} {l u v t a b : ℤ}

theorem prefixed_cap (prefixProof : Prefix n)
    (ha : IsZeroSumFree A) (align : Oriented A p f) :
    zeros A f ≤ prefixCap n (Nat.card p.ker) := by
  have cheap := oriented_cap ha align
  unfold prefixCap
  split
  case isFalse => exact cheap
  rename_i size
  refine le_min cheap ?_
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
  have excl := prefixProof L (by omega)
  have ol : olsonConstant L ≤ target L := Nat.sInf_le excl
  have ht := lt_olsonConstant_of_isZeroSumFree hb
  change I.card ≤ candidate (Nat.card p.ker)
  unfold target at ol
  split at ol <;> rw [hcard] at ol <;> omega

#print axioms prefix_half
#print axioms prefixed_cap

end Arxiv.«2612.03591».Threshold
