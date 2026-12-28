/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitTable
public import SplitSeed
public import Broader
public import Descent166

/-!
# The sharp estimates from size 166 and both conclusions from order 13,694
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

theorem split_start {C : Finset G} (sub : C ⊆ A) (hc : 62 ≤ C.card) (bound : A.card < 187)
    (ha : IsZeroSumFree A) (onto : Function.Surjective p) (align : Oriented A p f)
    (hl : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*C.card ∨
      80 ≤ C.card ∧ 8*L*Nat.card p.ker < 11*C.card)
    (levels : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    ∃ k B : ℕ, 62 ≤ k ∧ k ≤ C.card ∧ repaid 166 (Nat.card p.ker) k B = true ∧
      Covers p C f B (weight C f-B) := by
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans sub)
  obtain ⟨g,hg,same⟩ := orient_subset sub align
  simp only [mul_assoc] at short
  have le := card_le_card sub
  have cap := Nat.mul_le_mul_right (Nat.card p.ker) hl
  have prod : L*Nat.card p.ker < 2*C.card := by omega
  have box := make_envelope (by omega) hf onto hg hl prod
    (by nlinarith [Nat.mul_le_mul_right C.card hc])
    (fun i hi => by rw [same _ hi]; exact levels _ hi) (headroom hf hg)
  have small : splitSize (Nat.card p.ker) L ≤ C.card := by
    unfold splitSize
    simp only [mul_assoc]
    omega
  obtain ⟨B,size,cov⟩ := combined_seed box small (by omega) (checked_split box.pos hl (by omega))
  exact ⟨_,B,by unfold splitSize; omega,small,size,covers_congr same cov⟩

theorem finish_split {C : Finset G} (hm : 166 ≤ A.card) (ht : A.card < 187)
    (way : Route C A) (hc : 62 ≤ C.card) (ha : IsZeroSumFree A)
    (crit : Critical A) (step : Lift.Progression C ∨ 80 ≤ C.card ∧ Lift.Broad C) : Estimate A := by
  have ready : ∃ (q : ℕ) (p : G →+ ZMod q) (L : ℕ),
      0 < q ∧ Function.Surjective p ∧ 1 ≤ L ∧
      (10*L*Nat.card p.ker < 13*C.card ∨ 80 ≤ C.card ∧ 8*L*Nat.card p.ker < 11*C.card) ∧
      ∀ i ∈ C, |Moment.signedPhase p i| ≤ (L : ℤ) := by
    rcases step with ⟨q,p,L,hq,onto,hl,le,box⟩ | ⟨hc',q,p,L,hq,onto,hl,le,box⟩
    · exact ⟨q,p,L,hq,onto,hl,Or.inl le,box⟩
    · exact ⟨q,p,L,hq,onto,hl,Or.inr ⟨hc',le⟩,box⟩
  obtain ⟨q,p,L,hq,onto,hl,short,box⟩ := ready
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient A p
  obtain ⟨k,B,low,le,test,start⟩ := split_start way.1 hc ht ha onto align hl short
    (fun i hi => (hf i).trans_le (box i hi))
  exact finish_paid hm (by omega) way ha crit onto align (by omega) le test start

theorem from_166 : FromSize 166 := by
  refine from_generation (by decide) ?_
  intro E _ _ _ D hm ha gen
  by_cases top : 187 ≤ D.card
  · exact from_187 E D top ha
  by_cases crit : Critical D
  case neg => exact outside crit
  obtain ⟨C,big,way,found⟩ := Rates.reach_split hm (by omega) ha crit gen
  exact finish_split (by omega) (by omega) way big ha crit found

theorem above_13694 : Above 13694 := size_cut from_166 (by decide) (by decide)

theorem target_13694 (G : Type) [AddCommGroup G] [Fintype G] (le : 13694 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_13694 G (by decide) le

theorem erdos_olson_threshold_13694 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      13694 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_13694 G le)).1 A

theorem subocz_conjecture_13694 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 13694 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_13694 G le)).2.1

#print axioms split_start
#print axioms finish_split
#print axioms from_166
#print axioms above_13694
#print axioms target_13694
#print axioms erdos_olson_threshold_13694
#print axioms subocz_conjecture_13694

end Arxiv.«2612.03591».Threshold
