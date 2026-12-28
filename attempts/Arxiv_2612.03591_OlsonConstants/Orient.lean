/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Recover
public import Guard
public import Phase

/-!
# Choosing signs and a restoration path for an arbitrary subset
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Moment Coverage

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A C R : Finset G} {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ}

theorem injective_signs (hf : IsZeroSumFree A) (R : Finset G) :
    Set.InjOn (signed R id) A := by
  intro i hi j hj eq
  simp only [signed,id_eq] at eq
  split at eq <;> split at eq
  · exact neg_injective eq
  · have inv := pair_involution hf hi (show -i ∈ A by rw [eq]; exact hj)
    exact inv.trans eq
  · have inv := pair_involution hf hj (show -j ∈ A by rw [← eq]; exact hi)
    exact eq.trans inv.symm
  · exact eq

theorem unique_signs (hf : IsZeroSumFree A) (hr : R ⊆ A) :
    ∃ x : G, (reps A (signed R id) x).card = 1 := by
  have twice : signed R (signed R (id : G → G)) = id := by
    funext i
    by_cases h : i ∈ R <;> simp [signed,h]
  exact (some_signing_iff A _).mp ⟨R,hr,by rw [twice]; exact hf⟩

def Oriented (A : Finset G) (p : G →+ ZMod q) (f : G → G × ℤ) : Prop :=
  Compatible p A f ∧
  (∀ i ∈ A, 0 ≤ (f i).2 ∧ 2*(f i).2 ≤ q) ∧
  (∀ i ∈ A, (f i).2 = 0 → (f i).1 = i) ∧
  ∃ R ⊆ A, (fun i => (f i).1) = signed R id

theorem orient [NeZero q] (A : Finset G) (p : G →+ ZMod q) :
    ∃ f, Oriented A p f ∧ ∀ i, (f i).2 = |signedPhase p i| := by
  let R := A.filter (fun i => signedPhase p i < 0)
  let f := fun i => (signed R id i, |signedPhase p i|)
  refine ⟨f,⟨?_,?_,?_,R,filter_subset _ _,rfl⟩,fun _ => rfl⟩
  · intro i hi
    simp only [f,signed,R,mem_filter,hi,true_and,id_eq]
    split
    · next h => rw [abs_of_neg h,map_neg,Int.cast_neg,signed_cast]
    · next h => rw [abs_of_nonneg (by omega),signed_cast]
  · intro i _
    refine ⟨abs_nonneg _,?_⟩
    change 2*|signedPhase p i| ≤ _
    have h := ZMod.natAbs_valMinAbs_le (p i)
    rw [← Int.natCast_natAbs]
    unfold signedPhase
    omega
  · intro i _ hz
    have h : signedPhase p i = 0 := abs_eq_zero.mp hz
    simp [f,signed,R,h]

theorem path {U : ℕ} (sub : C ⊆ A)
    (cost : (sums A (fun j => (f j).1)).card ≤ U) :
    Chain C f (fun _ => U) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A ⊆ C
    · rw [Subset.antisymm he sub]
      exact Chain.seed
    obtain ⟨i,hi,miss⟩ := not_subset.mp he
    have mono : sums (A.erase i) (fun j => (f j).1) ⊆ sums A (fun j => (f j).1) := by
      intro z hz
      obtain ⟨S,hs,rfl⟩ := mem_sums.mp hz
      exact mem_sums.mpr ⟨_,hs.trans (erase_subset _ _),rfl⟩
    have prev := ih _ (erase_ssubset hi) (subset_erase.mpr ⟨sub,miss⟩)
      ((card_le_card mono).trans cost)
    rw [← insert_erase hi]
    exact Chain.step prev (notMem_erase _ _) (by rw [insert_erase hi]; exact cost)

#print axioms injective_signs
#print axioms unique_signs
#print axioms orient
#print axioms path

end Arxiv.«2612.03591».Threshold
