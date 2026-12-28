/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Border

/-!
# Retention of generation with a uniform lower bound
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}
  {m j w t : ℕ}

theorem idle_prior (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E]
    (r : ℕ) : Prior E r 0 := by
  refine ⟨fun _ => Fifth.support_fifth,fun B _ size _ => ?_⟩
  nlinarith [Nat.mul_le_mul size.le size.le]

theorem keep_generating (hf : IsZeroSumFree C) (hc : 750 < C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (bound : 800*(sums C id).card ≤ 470*C.card*(C.card+1)) {x : G} (hx : x ∈ C) :
    AddSubgroup.closure (C.erase x : Set G) = ⊤ := by
  have he := card_erase_of_mem hx
  have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
  have big : 750 ≤ (C.erase x).card := by omega
  by_contra fail
  have h := proper_halving hx gen fail
  rw [show C.card = (C.erase x).card+1 by omega] at bound
  nlinarith [third_margin hf' big,Nat.mul_le_mul_right (C.erase x).card big]

theorem reach_upper (hm : 1000 ≤ m)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (bound : 2*t ≤ m*(m+1)) (room : t ≤ Fintype.card G)
    (eq : j+C.card=m) (hc : 19*m < 20*(C.card+1))
    (rem : w+(sums C id).card ≤ t) (init : Launch m j w) :
    ∃ B ⊆ C, 20*B.card ≤ 19*m ∧ 19*m < 20*(B.card+1) ∧
      AddSubgroup.closure (B : Set G) = ⊤ ∧
      23*m*m+1000*(sums B id).card ≤ 1000*t := by
  induction C using Finset.strongInductionOn generalizing j w with
  | _ C ih =>
    by_cases late : 20*C.card ≤ 19*m
    · have := launch_finish hm (by omega) init
      exact ⟨C,Subset.refl _,late,hc,gen,by omega⟩
    obtain ⟨x,hx,d,loss,gain⟩ := enough_loss hm (idle_prior G m) hf gen (by omega)
      (by omega) (by omega) (w := w) (by omega)
    have size : 800*(sums C id).card ≤ 470*C.card*(C.card+1) := by
      have h : 19*m ≤ 20*C.card := by omega
      nlinarith [Nat.mul_le_mul h h,Nat.mul_le_mul_right m hm]
    have hn := keep_generating hf (by omega) gen size hx
    have h' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have he := card_erase_of_mem hx
    obtain ⟨B,hB,good⟩ := ih _ (erase_ssubset hx) h' hn
      (show j+1+(C.erase x).card=m by omega) (by omega) (w := w+d) (by omega)
      (launch_step hm init gain)
    exact ⟨B,hB.trans (erase_subset _ _),good⟩

#print axioms idle_prior
#print axioms keep_generating
#print axioms reach_upper

end Arxiv.«2612.03591».Threshold
