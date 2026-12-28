/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Formula

/-!
# Single exclusions giving the two inequalities and the sharpened comparison

For an exceptional odd order a noncyclic group is tested one size earlier.
For every cyclic group the exclusion agrees with the known lower
construction up to the single step from the maximum to the Olson constant.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bounds

open Finset Growth

theorem exceptional_value {s n : ℕ} (hs : 1 ≤ s) (eq : 2*n = 25*s*(s+1)) :
    candidate n = 5*s+2 := by
  have hn : 7 ≤ n := by nlinarith
  have lt : candidate n*candidate n < 2*n := candidate_square (by omega)
  refine le_antisymm ?_ ((covered_iff_candidate hn).mp (.inr (.inr ⟨s,hs,rfl,eq⟩)))
  by_contra! h
  have he : 5*s+3 ≤ candidate n := by omega
  nlinarith [Nat.mul_le_mul he he]

def Special (n : ℕ) : Prop := Odd n ∧ ∃ s : ℕ, 1 ≤ s ∧ 2*n = 25*s*(s+1)

variable {G : Type*} [AddCommGroup G] [Fintype G]

open scoped Classical in
noncomputable def target (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  if Special (Fintype.card G) ∧ ¬IsAddCyclic G then candidate (Fintype.card G)
  else candidate (Fintype.card G)+1

def TargetExcluded (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ A : Finset G, A.card = target G → ¬ IsZeroSumFree A

theorem target_conclusions (ex : TargetExcluded G) :
    (∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) ∧
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) ∧
    (Special (Fintype.card G) → ¬IsAddCyclic G →
      olsonConstant G < olsonConstant (ZMod (Fintype.card G))) := by
  have lo := candidate_lower (Fintype.card_pos (α := G))
  have hi : olsonConstant G ≤ target G := Nat.sInf_le ex
  have bound : olsonConstant G ≤ candidate (Fintype.card G)+1 := by
    unfold target at hi
    split at hi <;> omega
  refine ⟨erdos_of_square ?_,by omega,?_⟩
  · intro A hf
    have ht := lt_olsonConstant_of_isZeroSumFree hf
    have hu : A.card ≤ candidate (Fintype.card G) := by omega
    exact (Nat.mul_le_mul hu hu).trans_lt (candidate_square Fintype.card_pos)
  · intro sp nc
    rw [target,ite_eq_left ⟨sp,nc⟩] at hi
    exact hi.trans_lt lo

theorem target_cyclic {n : ℕ} [NeZero n] (ex : TargetExcluded (ZMod n)) :
    olsonConstant (ZMod n) = candidate n+1 := by
  have ht : target (ZMod n) = candidate n+1 := by
    simp [target,ZMod.card,show IsAddCyclic (ZMod n) by infer_instance]
  exact exact_cyclic (NeZero.pos _) (fun A h => ex A (h.trans ht.symm))

theorem small_target (hn : Fintype.card G ≤ 5) : TargetExcluded G := by
  classical
  have no : ¬ Special (Fintype.card G) := by
    rintro ⟨_,s,hs,he⟩
    nlinarith
  intro A ha hf
  simp [target,no,candidate,hn] at ha
  have h := half_order hf
  omega

/-- Large-order input including the assertion of cyclicity in the exceptional case. -/
def StrongAsymptotic (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ A : Finset G, 96 ≤ A.card → IsZeroSumFree A →
    A.card*A.card/2+2 ≤ Fintype.card G ∧
    (Odd (Fintype.card G) → A.card*(A.card+1)/2 ≤ Fintype.card G+1 ∨
      IsAddCyclic G ∧ ∃ s : ℕ, 1 ≤ s ∧ A.card = 5*s+2 ∧ 2*Fintype.card G = 25*s*(s+1))

theorem large_target (hn : 4558 ≤ Fintype.card G) (large : StrongAsymptotic G) :
    TargetExcluded G := by
  intro A ha hf
  have h₁ : A.card*A.card < 2*Fintype.card G ∧
      (Odd (Fintype.card G) → A.card*(A.card+1) < 2*(Fintype.card G+2) ∨
        IsAddCyclic G ∧ ∃ s : ℕ, 1 ≤ s ∧ A.card = 5*s+2 ∧ 2*Fintype.card G = 25*s*(s+1)) := by
    by_cases h : 96 ≤ A.card
    · obtain ⟨hl,hh⟩ := large A h hf
      refine ⟨by omega,fun ho => (hh ho).imp (by omega) id⟩
    · have hu : A.card ≤ 95 := by omega
      have ht := Nat.mul_le_mul hu (Nat.add_le_add_right hu 1)
      have := Nat.mul_le_mul hu hu
      refine ⟨by omega,fun hodd => .inl ?_⟩
      obtain ⟨v,hv⟩ := hodd
      omega
  unfold target at ha
  split at ha
  · rename_i h
    obtain ⟨⟨odd,s,hs,he⟩,nc⟩ := h
    have hh := (h₁.2 odd).resolve_right (fun e => nc e.1)
    rw [ha,exceptional_value hs he] at hh
    nlinarith
  · have allow : CoveredSize (Fintype.card G) A.card := by
      rcases Nat.even_or_odd (Fintype.card G) with even|odd
      · exact .inl ⟨even,h₁.1⟩
      exact .inr ((h₁.2 odd).imp id And.right)
    have := (covered_iff_candidate (by omega)).mp allow
    omega

theorem join_targets
    (small : ∀ (H : Type) [AddCommGroup H] [Fintype H],
      6 ≤ Fintype.card H → Fintype.card H ≤ 323 → TargetExcluded H)
    (medium : ∀ (H : Type) [AddCommGroup H] [Fintype H],
      324 ≤ Fintype.card H → Fintype.card H ≤ 4557 → TargetExcluded H)
    (large : ∀ (H : Type) [AddCommGroup H] [Fintype H],
      4558 ≤ Fintype.card H → StrongAsymptotic H)
    (H : Type) [AddCommGroup H] [Fintype H] : TargetExcluded H := by
  by_cases a : Fintype.card H ≤ 5
  · exact small_target a
  by_cases b : Fintype.card H ≤ 323
  · exact small H (by omega) b
  by_cases c : Fintype.card H ≤ 4557
  · exact medium H (by omega) c
  exact large_target (by omega) (large H (by omega))

#print axioms exceptional_value
#print axioms target_conclusions
#print axioms target_cyclic
#print axioms small_target
#print axioms large_target
#print axioms join_targets

end Arxiv.«2612.03591».Bounds
