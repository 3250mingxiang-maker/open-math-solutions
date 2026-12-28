/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import SevenRows
public import SevenArithmetic

/-!
# The sharp triangular bound at seven times a prime
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

variable {a b c d i j k p r s t : ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] [Fact p.Prime]

theorem seven_prime_triangle (hp : 11 ≤ p) (hc : Fintype.card G = 7*p)
    {A : Finset G} (hf : IsZeroSumFree A) : A.card*(A.card+1) ≤ 14*p+2 := by
  obtain ⟨a,b,c,d,i,j,k,size,hi,hj,hk,charge⟩ := rows_of_seven (p := p) (by omega) hc hf
  rw [size]
  exact seven_triangle hp hi hj hk charge

theorem target_seven_prime (hp : 11 ≤ p) (hc : Fintype.card G = 7*p) : TargetExcluded G := by
  refine triangle_suffices (by omega) ?_
  intro A hf
  have := seven_prime_triangle hp hc hf
  omega

theorem cyclic_seven_prime (hp : 11 ≤ p) :
    olsonConstant (ZMod (7*p)) = candidate (7*p)+1 :=
  target_cyclic (target_seven_prime hp (ZMod.card (7*p)))

#print axioms seven_prime_triangle
#print axioms target_seven_prime
#print axioms cyclic_seven_prime

end Arxiv.«2612.03591».Fibres
