/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FasterBalls
public import Rate1225
public import Rate1200
public import Rate1155
public import Rate1100
public import Rate1020

/-!
# Choosing one of five Fourier estimates or using ordinary deletion
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Arxiv.«2612.03591».Bracket

def pace (b N c : ℕ) : ℕ :=
  if 40*c ≤ b ∧ 140*c ≤ N then 1225 else
  if 30*c ≤ b ∧ 100*c ≤ N then 1200 else
  if 20*c ≤ b ∧ 75*c ≤ N then 1155 else
  if 14*c ≤ b ∧ 55*c ≤ N then 1100 else
  if 9*c ≤ b ∧ 50*c ≤ N then 1020 else
  0

def speed (m c u : ℕ) : ℕ :=
  pace (min (u+2) (baseline c-2)) (max (baseline m) (u+baseline c)) c

def gain (m c u : ℕ) : ℕ :=
  let r := speed m c u
  if r = 0 then cost c u else r*c/1000+1

variable {m c b N R u : ℕ}

theorem paces (ne : pace b N c ≠ 0) :
    ∃ T H, T*c ≤ b ∧ 0 < T ∧ H*c ≤ N ∧ Lift.Attainable T H (pace b N c) := by
  unfold pace at *
  split_ifs at * with p40 p30 p20 p14 p9
  · exact ⟨40,140,p40.1,by decide,p40.2,Lift.rate1225⟩
  · exact ⟨30,100,p30.1,by decide,p30.2,Lift.rate1200⟩
  · exact ⟨20,75,p20.1,by decide,p20.2,Lift.rate1155⟩
  · exact ⟨14,55,p14.1,by decide,p14.2,Lift.rate1100⟩
  · exact ⟨9,50,p9.1,by decide,p9.2,Lift.rate1020⟩
  · contradiction

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem pace_bound (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (hi : (involutions C).card ≤ 8) (hc : 80 ≤ C.card)
    (rem : u+(sums C id).card ≤ Fintype.card G) (order : baseline m ≤ Fintype.card G) :
    Lift.Progression C ∨ ∃ g ∈ C, gain m C.card u + (sums (C.erase g) id).card ≤
      (sums C id).card := by
  by_cases zero : speed m C.card u = 0
  · right
    simp only [gain,zero,ite_true]
    exact pay hf (by omega) gen hi rem
  obtain ⟨g,hg,d,loss,upper⟩ := minimal_erasure hf (by omega)
  by_cases small : 1000*d ≤ speed m C.card u*C.card
  · left
    unfold speed at zero
    obtain ⟨T,H,low,pos,high,test⟩ := paces zero
    have bl := baseline_bound hf
    have big := Fifth.pair_linear hf (by omega)
    refine quiet_rate hf gen hi hc low pos (by omega) (by omega) (by omega) ?_ test
    intro x hx
    exact (Nat.mul_le_mul_left _ (upper x hx)).trans small
  · right
    refine ⟨g,hg,?_⟩
    simp only [gain,ite_eq_right zero]
    omega

#print axioms paces
#print axioms pace_bound

end Arxiv.«2612.03591».Threshold
