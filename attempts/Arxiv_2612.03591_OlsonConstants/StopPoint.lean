/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Prune

/-!
# A small simultaneous boundary for all signed directions
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Moment

variable {m c w t d : ℕ}

theorem ample_start (hm : 1000 ≤ m) (hc : 19*m < 20*(c+1))
    (loss : 23*m*m+1000*w ≤ 1000*t) :
    442*m*m + 800*w ≤ 470*c*(c+1) + 800*t := by
  have h : 19*m ≤ 20*(c+1) := hc.le
  by_cases le : c ≤ m
  · nlinarith [Nat.mul_le_mul h h,Nat.mul_le_mul_right m hm]
  nlinarith [Nat.mul_le_mul (le_of_not_ge le) (le_of_not_ge le)]

theorem ample_end (hm : 1000 ≤ m) (hc : 4*c ≤ 3*m)
    (lo : 1000*t+505*c*c ≤ 505*m*m+500*m+1000*w)
    (cost : 442*m*m + 800*w ≤ 470*c*(c+1) + 800*t) : False := by
  nlinarith [Nat.mul_le_mul hc hc,Nat.mul_le_mul_right m hm]

theorem ample_step {q : ℕ} (hc : 0 < c) (loss : d+q = w)
    (step : 47*c < 40*d) (cost : 442*m*m + 800*w ≤ 470*c*(c+1) + 800*t) :
    442*m*m + 800*q ≤ 470*(c-1)*(c-1+1) + 800*t := by
  rw [← Nat.sub_add_cancel hc] at cost step
  rw [← loss] at cost
  nlinarith

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G}

def Quiet (C : Finset G) : Prop :=
  ∀ x ∈ directions C, 40*boundary (core C id) x ≤ 47*C.card

theorem second_stop (hm : 1000 ≤ m) (prior : Prior G m t)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (hc : 3*m < 4*(C.card+1)) (top : 20*C.card ≤ 19*m)
    (loss : 23*m*m+1000*(sums C id).card ≤ 1000*t)
    (cost : 442*m*m + 800*(sums C id).card ≤ 470*C.card*(C.card+1) + 800*t) :
    ∃ B ⊆ C, 20*B.card ≤ 19*m ∧ 3*m < 4*B.card ∧
      AddSubgroup.closure (B : Set G) = ⊤ ∧
      23*m*m+1000*(sums B id).card ≤ 1000*t ∧ Quiet B := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    have big : 3*m < 4*C.card := by
      by_contra! h
      exact ample_end hm h (prior.gap C hc (by omega) hf) cost
    obtain ⟨x,hx,d,h,move⟩ := minimal_erasure hf (by omega)
    by_cases small : 40*d ≤ 47*C.card
    · refine ⟨C,Subset.refl _,top,big,gen,loss,fun g hg => ?_⟩
      have := move g hg
      omega
    have next := retained hm prior hf (by omega) big gen (by nlinarith) hx
    have pot := ample_step (by omega) h (by omega) cost
    have he := card_erase_of_mem hx
    rw [← he] at pot
    obtain ⟨B,hB,good⟩ := ih _ (erase_ssubset hx)
      (fun _ h => hf _ (h.trans (erase_subset _ _))) next (by omega) (by omega) (by omega) pot
    exact ⟨B,hB.trans (erase_subset _ _),good⟩

#print axioms ample_start
#print axioms ample_end
#print axioms ample_step
#print axioms second_stop

end Arxiv.«2612.03591».Threshold
