/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Hold

/-!
# Using the moment argument at the size of the remaining set
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {m r t w c : ℕ}

theorem rescale_arithmetic (hm : 1000 ≤ m) (hc : 500 < c) (top : 20*c ≤ 19*m)
    (bound : 2*t ≤ m*(m+1)) (cost : 442*m*m+800*w ≤ 470*c*(c+1)+800*t) :
    ∃ r, 1000 ≤ r ∧ r ≤ m ∧ r ≤ 2*c ∧ 20*c ≤ 19*r ∧ 2*w ≤ r*(r+1) := by
  let r := max 1000 ((20*c+18)/19)
  have h : 20*c ≤ 19*r := by unfold r; omega
  refine ⟨r,by unfold r; omega,by unfold r; omega,by unfold r; omega,h,?_⟩
  have le : c ≤ m := by omega
  nlinarith [Nat.mul_le_mul h h,Nat.mul_le_mul le le,
    Nat.mul_le_mul_right m hm,Nat.mul_le_mul_right c hc.le]

theorem direct_arithmetic (hm : 1000 ≤ m) (small : 25*c ≤ 18*m)
    (bound : 2*t ≤ m*(m+1)) (cost : 442*m*m+800*w ≤ 470*c*(c+1)+800*t) :
    2*w+14*c+1024 < c*c := by
  nlinarith [Nat.mul_le_mul small small,Nat.mul_le_mul_right m hm]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem rescale (hm : 1000 ≤ m) (hc : 500 < C.card) (top : 20*C.card ≤ 19*m)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (room : t ≤ Fintype.card G) (order : m*m ≤ 5*Fintype.card G)
    (bound : 2*t ≤ m*(m+1)) (loss : 23*m*m+1000*(sums C id).card ≤ 1000*t)
    (cost : 442*m*m+800*(sums C id).card ≤ 470*C.card*(C.card+1)+800*t) (q : Quiet C) :
    ∃ r, ∃ Z : Finset G, Window r C Z := by
  obtain ⟨s,hs,le,lo,hi,short⟩ := rescale_arithmetic hm hc top bound cost
  have sq := Nat.mul_le_mul le le
  have rem : 23*s*s+1000*(sums C id).card ≤ 1000*Fintype.card G := by nlinarith
  obtain ⟨Z,thick,side,moves⟩ := choose_side hs (idle_prior G s) hf lo rem q
  obtain ⟨wide,balls⟩ := sharp_balls hs (idle_prior G s) hf lo hi gen short
  exact ⟨s,Z,hs,lo,hi,sq.trans order,gen,hf,thick,side,moves,wide,balls⟩

#print axioms rescale_arithmetic
#print axioms direct_arithmetic
#print axioms rescale

end Arxiv.«2612.03591».Threshold
