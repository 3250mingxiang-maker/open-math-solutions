/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Orient

/-!
# A restoration path retaining the support budget at each size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A C : Finset G}

def ceilingAt (k : ℕ) : ℕ := 3*(k+1)*(k+2)/5

def Route (C A : Finset G) : Prop :=
  C ⊆ A ∧ ∀ (D R : Finset G) (f : G → G × ℤ), (fun i => (f i).1) = signed R id →
    Chain D f ceilingAt C → Chain D f ceilingAt A

theorem route_self (A : Finset G) : Route A A :=
  ⟨Subset.rfl,fun _ _ _ _ h => h⟩

theorem restricted_signs (C R : Finset G) :
    (sums C (signed R id)).card = (sums C id).card := by
  have he : sums C (signed R id) = sums C (signed (C ∩ R) id) := by
    have local_eq (S : Finset G) (hs : S ⊆ C) :
        ∑ i ∈ S, signed R id i = ∑ i ∈ S, signed (C ∩ R) id i :=
      sum_congr rfl fun i hi => by simp [signed,hs hi]
    ext y
    constructor
    · intro hy
      obtain ⟨S,hs,rfl⟩ := mem_sums.mp hy
      exact mem_sums.mpr ⟨S,hs,(local_eq S hs).symm⟩
    · intro hy
      obtain ⟨S,hs,rfl⟩ := mem_sums.mp hy
      exact mem_sums.mpr ⟨S,hs,local_eq S hs⟩
  rw [he,signed_card inter_subset_left]

theorem route_erase {x : G} (hx : x ∈ C) (way : Route C A)
    (upper : 5*(sums C id).card ≤ 3*C.card*(C.card+1)) : Route (C.erase x) A := by
  refine ⟨(erase_subset _ _).trans way.1,?_⟩
  intro D R f sign before
  apply way.2 D R f sign
  rw [← insert_erase hx]
  apply Chain.step before (notMem_erase _ _)
  rw [insert_erase hx,sign,restricted_signs]
  have eq : (C.erase x).card+1 = C.card := card_erase_add_one hx
  unfold ceilingAt
  rw [show (C.erase x).card + 2 = C.card + 1 by omega,eq,Nat.le_div_iff_mul_le (by decide)]
  omega

theorem route_path {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ}
    (way : Route C A) (align : Oriented A p f) : Chain C f ceilingAt A := by
  obtain ⟨_,_,_,R,_,sign⟩ := align
  exact way.2 _ R _ sign Chain.seed

#print axioms route_self
#print axioms restricted_signs
#print axioms route_erase
#print axioms route_path

end Arxiv.«2612.03591».Threshold
