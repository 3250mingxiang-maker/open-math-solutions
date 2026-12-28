/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Itinerary

/-!
# Restoration with a budget chosen separately at each size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A C : Finset G}

def Trail (allow : ℕ → ℕ) (C A : Finset G) : Prop :=
  C ⊆ A ∧ ∀ (D R : Finset G) (f : G → G × ℤ), (fun i => (f i).1) = signed R id →
    Chain D f allow C → Chain D f allow A

variable {allow : ℕ → ℕ}

theorem trail_self (A : Finset G) : Trail allow A A :=
  ⟨Subset.rfl,fun _ _ _ _ h => h⟩

theorem trail_erase {x : G} (hx : x ∈ C) (way : Trail allow C A)
    (upper : (sums C id).card ≤ allow (C.card-1)) : Trail allow (C.erase x) A := by
  refine ⟨(erase_subset _ _).trans way.1,?_⟩
  intro D R f sign before
  apply way.2 D R f sign
  rw [← insert_erase hx]
  apply Chain.step before (notMem_erase _ _)
  rw [insert_erase hx,sign,restricted_signs,card_erase_of_mem hx]
  exact upper

theorem trail_chain {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ}
    (way : Trail allow C A) (align : Oriented A p f) : Chain C f allow A := by
  obtain ⟨_,_,_,R,_,sign⟩ := align
  exact way.2 _ R _ sign Chain.seed

def linearRoom (b c : ℕ) : ℕ := c*c-b*c

#print axioms trail_self
#print axioms trail_erase
#print axioms trail_chain

end Arxiv.«2612.03591».Threshold
