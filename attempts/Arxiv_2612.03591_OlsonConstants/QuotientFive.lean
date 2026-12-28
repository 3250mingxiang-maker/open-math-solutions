/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FiveRows
public import FiveArithmetic

/-!
# The sharp triangular bound at five times a prime
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {a b c i j p r s : ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem triangle_suffices (hn : 7 ≤ Fintype.card G)
    (upper : ∀ A : Finset G, IsZeroSumFree A →
      A.card*(A.card+1) ≤ 2 * Fintype.card G + 2) : TargetExcluded G := by
  intro A size hf
  have bound := upper A hf
  unfold target at size
  split at size
  · next h =>
    obtain ⟨_,s,hs,eq⟩ := h.1
    rw [exceptional_value hs eq] at size
    nlinarith
  · have le : A.card ≤ candidate (Fintype.card G) :=
      (covered_iff_candidate hn).mp (.inr (.inl (by omega)))
    omega

variable [Fact p.Prime]

theorem five_prime_triangle (hp : 7 ≤ p) (hc : Fintype.card G = 5*p)
    {A : Finset G} (hf : IsZeroSumFree A) : A.card*(A.card+1) ≤ 10*p+2 := by
  obtain ⟨a,b,c,i,j,size,hi,hj,charge⟩ := rows_of_five (p := p) (by omega) hc hf
  rw [size]
  exact five_triangle hp Fact.out hi hj charge

theorem target_five_prime (hp : 7 ≤ p) (hc : Fintype.card G = 5*p) : TargetExcluded G := by
  refine triangle_suffices (by omega) ?_
  intro A hf
  have := five_prime_triangle hp hc hf
  omega

theorem cyclic_five_prime (hp : 7 ≤ p) :
    olsonConstant (ZMod (5*p)) = candidate (5*p)+1 :=
  target_cyclic (target_five_prime hp (ZMod.card (5*p)))

#print axioms triangle_suffices
#print axioms five_prime_triangle
#print axioms target_five_prime
#print axioms cyclic_five_prime

end Arxiv.«2612.03591».Fibres
