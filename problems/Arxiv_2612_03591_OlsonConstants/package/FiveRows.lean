/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RowProfile
public import FifthInequality

/-!
# The two nonzero rows in a quotient of order five
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {a b c i j p r s : ℕ}

theorem five_cost (b t : ZMod 5 → ℕ)
    (cert : Charged p {1,2} a b t) : AtFive a (b 1) (b 2) (t 1) (t 2) p := by
  intro r hr s hs mod
  let take := fun q : ZMod 5 => if q = 1 then r else s
  have neq : (1 : ZMod 5) ≠ 2 := by decide
  have first : take 1 = r := by simp [take]
  have second : take 2 = s := by simp [take,neq.symm]
  have lim : ∀ q ∈ ({1,2} : Finset (ZMod 5)), take q ≤ b q := by
    simp only [forall_mem_insert,mem_singleton,forall_eq,first,second]
    exact ⟨hr,hs⟩
  have eq : (∑ q ∈ ({1,2} : Finset (ZMod 5)), take q • q) =
      ∑ q ∈ ({1,2} : Finset (ZMod 5)), t q • q := by
    have he := (ZMod.natCast_eq_natCast_iff (r+2*s) (t 1+2*t 2) 5).mpr mod
    simp only [sum_pair neq,first,second,nsmul_eq_mul,mul_one]
    push_cast at he
    simpa only [mul_comm (2 : ZMod 5)] using he
  have test := cert take lim eq
  simpa only [sum_pair neq,first,second,forall_mem_insert,mem_singleton,forall_eq] using test

variable {G : Type*} [AddCommGroup G] [Fintype G] [Fact p.Prime]

theorem rows_of_five (hp : 2 < p) (hc : Fintype.card G = 5*p)
    {A : Finset G} (hf : IsZeroSumFree A) :
    ∃ a b c i j, A.card = a+b+c ∧ i ≤ b ∧ j ≤ c ∧ AtFive a b c i j p := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨π,ι,data⟩ := prime_quotient 5 hc
  obtain ⟨a,b,t,size,_,mark,test⟩ := profile data hp {1,2} (by decide) (by decide) hf
  rw [sum_pair (by decide : (1 : ZMod 5) ≠ 2),← add_assoc] at size
  exact ⟨a,_,_,_,_,size,mark 1,mark 2,five_cost _ _ test⟩

#print axioms five_cost
#print axioms rows_of_five

end Arxiv.«2612.03591».Fibres
