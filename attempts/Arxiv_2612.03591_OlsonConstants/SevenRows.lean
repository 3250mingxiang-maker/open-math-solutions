/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Recentering

/-!
# Recovering the three count variables in a quotient of order seven
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

variable {a b c d i j k p r s t : ℕ}

theorem seven_cost (b v : ZMod 7 → ℕ)
    (cert : Charged p {1,2,3} a b v) :
    Seventh a (b 1) (b 2) (b 3) (v 1) (v 2) (v 3) p := by
  intro r hr s hs t ht mod
  let take := fun q : ZMod 7 => if q = 1 then r else if q = 2 then s else t
  have miss : (1 : ZMod 7) ∉ ({2,3} : Finset (ZMod 7)) := by decide
  have neq : (2 : ZMod 7) ≠ 3 := by decide
  have first : take 1 = r := by simp [take]
  have second : take 2 = s := by simp [take,show (2 : ZMod 7) ≠ 1 by decide]
  have third : take 3 = t := by simp [take,show (3 : ZMod 7) ≠ 1 by decide,neq.symm]
  have lim : ∀ q ∈ ({1,2,3} : Finset (ZMod 7)), take q ≤ b q := by
    simp only [forall_mem_insert,mem_singleton,forall_eq,first,second,third]
    exact ⟨hr,hs,ht⟩
  have eq : (∑ q ∈ ({1,2,3} : Finset (ZMod 7)), take q • q) =
      ∑ q ∈ ({1,2,3} : Finset (ZMod 7)), v q • q := by
    have he := (ZMod.natCast_eq_natCast_iff (r+2*s+3*t) (v 1+2*v 2+3*v 3) 7).mpr mod
    simp only [sum_insert miss,sum_pair neq,first,second,third,nsmul_eq_mul,mul_one]
    push_cast at he
    simpa only [mul_comm (2 : ZMod 7),mul_comm (3 : ZMod 7),add_assoc] using he
  have test := cert take lim eq
  simpa only [sum_insert miss,sum_pair neq,first,second,third,
    forall_mem_insert,mem_singleton,forall_eq,add_assoc] using test

variable {G : Type*} [AddCommGroup G] [Fintype G] [Fact p.Prime]

theorem rows_of_seven (hp : 2 < p) (hc : Fintype.card G = 7*p)
    {A : Finset G} (hf : IsZeroSumFree A) :
    ∃ a b c d i j k, A.card = a+b+c+d ∧ i ≤ b ∧ j ≤ c ∧ k ≤ d ∧
      Seventh a b c d i j k p := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨π,ι,data⟩ := prime_quotient 7 hc
  obtain ⟨a,b,v,size,_,mark,test⟩ := profile data hp {1,2,3} (by decide) (by decide) hf
  rw [sum_insert (by decide : (1 : ZMod 7) ∉ ({2,3} : Finset (ZMod 7))),
    sum_pair (by decide : (2 : ZMod 7) ≠ 3),← add_assoc,← add_assoc] at size
  exact ⟨a,_,_,_,_,_,_,size,mark 1,mark 2,mark 3,seven_cost _ _ test⟩

#print axioms seven_cost
#print axioms rows_of_seven

end Arxiv.«2612.03591».Fibres
