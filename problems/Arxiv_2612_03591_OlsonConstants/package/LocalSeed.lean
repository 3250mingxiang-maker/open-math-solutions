/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import AllSeeds
public import Travel

/-!
# A central interval with a controlled cost at every size from 200 to 999
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A E C : Finset G} {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ} {h L : ℕ} {B : ℤ}

theorem local_seed (box : Rectangle p A E f h L) (bound : A.card < 1000) :
    ∃ B, Safe h A.card B ∧ Covers p A f B (weight A f-B) := by
  have sh := box.short
  have levels := box.levels
  have sz : 10*(L : ℤ)*h < 13*A.card := by exact_mod_cast sh
  by_cases tall : 11 ≤ L ∨ L = 10 ∧ 48 ≤ h
  · have height : 10 ≤ L := by omega
    have small : 5*h ≤ A.card := by nlinarith [Nat.mul_le_mul_right h height]
    exact ⟨2*L,⟨by omega,.inl ⟨by nlinarith,small⟩⟩,(tall_seed box tall).2⟩
  by_cases mid : 3 ≤ L
  · have few : L ≤ 10 := by omega
    have gain := gains_two mid
    have upper : 30*h ≤ 13*A.card := by nlinarith [Nat.mul_le_mul_right h mid]
    refine ⟨5*L-gains L 2,⟨?_,Or.inr ?_⟩,intermediate_cover box mid few⟩
    · split at gain <;> omega
    by_cases lo : h ≤ 47
    · exact .inl ⟨lo,by split at gain <;> omega⟩
    exact .inr (.inl ⟨by omega,upper,by split at gain <;> omega⟩)
  have low : L ≤ 2 := by omega
  have ht : 10*h ≤ 13*A.card := by nlinarith [Nat.mul_le_mul_right h levels]
  have seed := shallow_cover box low
  rw [turns,ite_eq_left bound] at seed
  exact ⟨2*(15 : ℤ)+2,⟨by decide,.inr (.inr (.inr
    ⟨shallow_large box low,ht,by decide⟩))⟩,seed⟩

theorem local_start (sub : C ⊆ A) (hc : 200 ≤ C.card) (bound : A.card < 1000)
    (ha : IsZeroSumFree A) (onto : Function.Surjective p) (align : Oriented A p f)
    (hl : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*C.card)
    (levels : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    ∃ B, Safe (Nat.card p.ker) C.card B ∧ Covers p C f B (weight C f-B) := by
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans sub)
  obtain ⟨g,hg,same⟩ := orient_subset sub align
  have box := make_rectangle hc hf onto hg hl short
    (fun i hi => by rw [same _ hi]; exact levels _ hi) (headroom hf hg)
  obtain ⟨B,size,cov⟩ := local_seed box ((card_le_card sub).trans_lt bound)
  exact ⟨B,size,covers_congr same cov⟩

theorem local_restore (way : Route C A) (hc : 200 ≤ C.card) (ha : IsZeroSumFree A)
    (onto : Function.Surjective p) (align : Oriented A p f)
    (cap : KernelBounds (Nat.card p.ker) (zeros A f)) (size : Safe (Nat.card p.ker) C.card B)
    (start : Covers p C f B (weight C f-B)) : Covers p A f B (weight A f-B) := by
  have steps := route_path way align
  obtain ⟨hp,nn,_,R,_,eq⟩ := align
  have inj : Set.InjOn (fun i => (f i).1) A := by rw [eq]; exact injective_signs ha R
  exact recover steps onto start hp nn inj rfl le_rfl cap.1
    (show Fee (Nat.card p.ker) (zeros A f) C.card B ≤ _ from le_rfl)
    (fun _ hk _ => safe_room hc cap size hk)

#print axioms local_seed
#print axioms local_start
#print axioms local_restore

end Arxiv.«2612.03591».Threshold
