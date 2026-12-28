/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FullTable
public import PaidRoute

/-!
# An interval in every eligible wider progression
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

theorem full_seed (box : Strip p A E f h L) (start : k ≤ A.card)
    (test : fullPack m h L k = true) :
    ∃ B : ℕ, repaid m h k B = true ∧ Covers p A f B (weight A f-B) := by
  simp only [fullPack,Bool.or_eq_true] at test
  rcases test with pack|nums
  · exact pack_seed box start pack
  obtain ⟨top,lower,upper⟩ := initial_estimates box
  have low : k-(A.card-E.card) ≤ E.card := by omega
  have count := box.count
  have pass := List.all_eq_true.mp nums (A.card-E.card) (List.mem_range.mpr (by omega))
  simp only [variablePack,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pass
  rcases pass with (((bad | ⟨blocks,ok⟩) | ⟨ground,ok⟩) | ⟨_,next⟩) | rows
  · omega
  · exact ⟨_,ok,by simpa using block_seed box low blocks⟩
  · exact ⟨_,ok,by simpa using low_seed box low ground lower⟩
  · obtain ⟨t,_,check⟩ := List.any_eq_true.mp next
    simp only [Bool.and_eq_true] at check
    exact ⟨_,check.2,climb_seed box low check.1 lower⟩
  obtain ⟨arg,_,pass⟩ := List.any_eq_true.mp rows
  exact band_seed box low pass

theorem full_start {C : Finset G} (sub : C ⊆ A) (hc : 80 ≤ C.card) (bound : A.card < 209)
    (ha : IsZeroSumFree A) (onto : Function.Surjective p) (align : Oriented A p f)
    (hl : 1 ≤ L) (short : 8*L*Nat.card p.ker < 11*C.card)
    (levels : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    ∃ k B : ℕ, 80 ≤ k ∧ k ≤ C.card ∧ repaid 187 (Nat.card p.ker) k B = true ∧
      Covers p C f B (weight C f-B) := by
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans sub)
  obtain ⟨g,hg,same⟩ := orient_subset sub align
  rw [mul_assoc] at short
  have le := card_le_card sub
  have cap := Nat.mul_le_mul_right (Nat.card p.ker) hl
  have box := make_envelope (by omega) hf onto hg hl (by omega)
    (by nlinarith [Nat.mul_le_mul_right C.card hc])
    (fun i hi => by rw [same _ hi]; exact levels _ hi) (headroom hf hg)
  have small : fullSize (Nat.card p.ker) L ≤ C.card := by
    unfold fullSize
    rw [mul_assoc]
    omega
  obtain ⟨B,size,cov⟩ := full_seed box small (checked_full box.pos hl (by omega))
  exact ⟨_,B,le_max_left _ _,small,size,covers_congr same cov⟩

#print axioms full_seed
#print axioms full_start

end Arxiv.«2612.03591».Threshold
