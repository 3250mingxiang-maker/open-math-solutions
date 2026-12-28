/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import WholeInterval
public import Anchors

/-!
# The descent cannot reach size 500 within the available support budget
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}
  {m t : ℕ}

theorem bottom_cost (hm : 1000 ≤ m) (bound : 2*t ≤ m*(m+1)) :
    470*500*501+800*t < 442*m*m+800*95791 := by
  nlinarith [Nat.mul_le_mul_right m hm]

theorem descend (hm : 1000 ≤ m) (bound : 2*t ≤ m*(m+1))
    (room : t ≤ Fintype.card G) (order : m*m ≤ 5*Fintype.card G)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (hc : 500 ≤ C.card) (top : 20*C.card ≤ 19*m)
    (loss : 23*m*m+1000*(sums C id).card ≤ 1000*t)
    (cost : 442*m*m+800*(sums C id).card ≤ 470*C.card*(C.card+1)+800*t)
    (base : 470*500*501+800*t < 442*m*m+800*95791) :
    ∃ B ⊆ C, 18*m < 25*B.card ∧ ∃ r, ∃ Z : Finset G, Window r B Z := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    have big : 500 < C.card := by
      by_contra! le
      have eq : C.card = 500 := by omega
      have hb := at_500 hf hc
      rw [eq] at cost
      omega
    obtain ⟨x,hx,d,h,move⟩ := minimal_erasure hf (by omega)
    by_cases small : 40*d ≤ 47*C.card
    · have quiet : Quiet C := fun g hg => by have := move g hg; omega
      obtain ⟨r,Z,win⟩ := rescale hm big top hf gen room order bound loss cost quiet
      refine ⟨C,Subset.refl _,?_,r,Z,win⟩
      by_contra! few
      exact (direct_arithmetic hm few bound cost).not_ge (local_lower win)
    have keep := secure hf big gen
      (by nlinarith [Nat.mul_le_mul_right m hm]) hx
    have pot := ample_step (by omega) h (by omega) cost
    have he := card_erase_of_mem hx
    rw [← he] at pot
    obtain ⟨B,hB,good⟩ := ih _ (erase_ssubset hx)
      (fun _ h => hf _ (h.trans (erase_subset _ _))) keep (by omega) (by omega) (by omega) pot
    exact ⟨B,hB.trans (erase_subset _ _),good⟩

#print axioms bottom_cost
#print axioms descend

end Arxiv.«2612.03591».Threshold
