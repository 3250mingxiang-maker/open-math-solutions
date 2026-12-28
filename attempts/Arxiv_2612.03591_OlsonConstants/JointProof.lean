/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SplitProof
public import LinearTrail
public import Available
public import RegularTable
public import Descent147

/-!
# The sharp estimates from size 147 and both conclusions from order 10,730
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u : ℤ}

theorem joint_start {C : Finset G} (sub : C ⊆ A) (hc : 52 ≤ C.card) (bound : A.card < 166)
    (ha : IsZeroSumFree A) (onto : Function.Surjective p) (align : Oriented A p f)
    (hl : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*C.card ∨
      80 ≤ C.card ∧ 40*L*Nat.card p.ker < 57*C.card)
    (levels : ∀ i ∈ C, (f i).2 ≤ (L : ℤ)) :
    ∃ k B : ℕ, 52 ≤ k ∧ k ≤ C.card ∧ withinFee 147 (Nat.card p.ker) k 33 B = true ∧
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
  have small : regularSize (Nat.card p.ker) L ≤ C.card := by
    unfold regularSize
    simp only [mul_assoc]
    omega
  obtain ⟨B,size,cov⟩ := pack_at
    (accept := withinFee 147 (Nat.card p.ker) (regularSize (Nat.card p.ker) L) 33)
    box small (by omega) (checked_regular box.pos hl (by omega))
  exact ⟨_,B,by unfold regularSize; omega,small,size,covers_congr same cov⟩

theorem finish_joint {C : Finset G} (hm : 147 ≤ A.card) (ht : A.card < 166)
    (way : Trail (linearRoom 33) C A) (hc : 52 ≤ C.card) (ha : IsZeroSumFree A)
    (crit : Critical A) (step : Lift.Progression C ∨ 80 ≤ C.card ∧ Lift.Longer C) : Estimate A := by
  have ready : ∃ (q : ℕ) (p : G →+ ZMod q) (L : ℕ),
      0 < q ∧ Function.Surjective p ∧ 1 ≤ L ∧
      (10*L*Nat.card p.ker < 13*C.card ∨ 80 ≤ C.card ∧ 40*L*Nat.card p.ker < 57*C.card) ∧
      ∀ i ∈ C, |Moment.signedPhase p i| ≤ (L : ℤ) := by
    rcases step with ⟨q,p,L,hq,onto,hl,le,box⟩ | ⟨hc',q,p,L,hq,onto,hl,le,box⟩
    · exact ⟨q,p,L,hq,onto,hl,Or.inl le,box⟩
    · exact ⟨q,p,L,hq,onto,hl,Or.inr ⟨hc',le⟩,box⟩
  obtain ⟨q,p,L,hq,onto,hl,short,box⟩ := ready
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,align,hf⟩ := orient A p
  obtain ⟨k,B,low,le,test,start⟩ := joint_start way.1 hc ht ha onto align hl short
    (fun i hi => (hf i).trans_le (box i hi))
  exact finish_linear hm (by omega) way ha crit onto align (by omega) le test start

theorem from_147 : FromSize 147 := by
  refine from_generation (by decide) ?_
  intro E _ _ _ D hm ha gen
  by_cases top : 166 ≤ D.card
  · exact from_166 E D top ha
  by_cases crit : Critical D
  case neg => exact outside crit
  obtain ⟨C,big,way,found⟩ := Rates.reach_joint hm (by omega) ha crit gen
  exact finish_joint (by omega) (by omega) way big ha crit found

theorem above_10730 : Above 10730 := size_cut from_147 (by decide) (by decide)

theorem target_10730 (G : Type) [AddCommGroup G] [Fintype G] (le : 10730 ≤ Fintype.card G) :
    TargetExcluded G :=
  from_cut above_10730 G (by decide) le

theorem erdos_olson_threshold_10730 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      10730 ≤ Fintype.card G → Real.sqrt (2 * Fintype.card G) ≤ A.card →
        ¬ IsZeroSumFree A := by
  intro G _ _ A le
  exact (target_conclusions (target_10730 G le)).1 A

theorem subocz_conjecture_10730 :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 10730 ≤ Fintype.card G →
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  intro G _ _ le
  exact (target_conclusions (target_10730 G le)).2.1

#print axioms joint_start
#print axioms finish_joint
#print axioms from_147
#print axioms above_10730
#print axioms target_10730
#print axioms erdos_olson_threshold_10730
#print axioms subocz_conjecture_10730

end Arxiv.«2612.03591».Threshold
