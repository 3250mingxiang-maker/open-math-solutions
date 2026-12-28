/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Accelerate
public import Guard

/-!
# Deleting down to the first stopping point
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}
  {m j w t : ℕ}

theorem enough_loss (hm : 1000 ≤ m) (prior : Prior G m t)
    (hf : IsZeroSumFree C) (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (le : C.card ≤ m) (hc : 19*m < 20*C.card)
    (size : 2*(sums C id).card ≤ m*(m+1))
    (rem : w+(sums C id).card ≤ Fintype.card G) :
    ∃ x ∈ C, ∃ d : ℕ, d+(sums (C.erase x) id).card ≤ (sums C id).card ∧
      LaunchGain m w d := by
  let a := m/10
  let u := width C (m/50)
  let v := Growth.slope u a
  have hlo : 188*m ≤ 100*u := by unfold u width; omega
  have hhi : u ≤ 2*m+1 := by unfold u width; omega
  have hv : v+1 ≤ u := by unfold v Growth.slope; omega
  have hs : 168*m ≤ 100*v := by unfold v Growth.slope a u width; omega
  obtain ⟨b,hb,fit,bm,gain⟩ := select_bound hm w hlo hhi hv hs
  have space := enough_space hm prior hf (by omega)
  obtain ⟨x,hx,loss⟩ := guaranteed_deletion hf (by omega) gen
    (few_involutions hm hf size) (tenth_capacity hm prior hf le) hb (by omega) (by omega)
  exact ⟨x,hx,_,loss,gain⟩

theorem first_stop (hm : 1000 ≤ m) (prior : Prior G m t)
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
    obtain ⟨x,hx,d,loss,gain⟩ := enough_loss hm prior hf gen (by omega)
      (by omega) (by omega) (w := w) (by omega)
    have size : 420*m*m+800*(sums C id).card ≤ 470*C.card*(C.card+1)+800*t := by
      have h : 19*m ≤ 20*C.card := by omega
      nlinarith [Nat.mul_le_mul h h]
    have hn := retained hm prior hf (by omega) (by omega) gen size hx
    have h' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have he := card_erase_of_mem hx
    obtain ⟨B,hB,good⟩ := ih _ (erase_ssubset hx) h' hn
      (show j+1+(C.erase x).card=m by omega) (by omega) (w := w+d) (by omega)
      (launch_step hm init gain)
    exact ⟨B,hB.trans (erase_subset _ _),good⟩

#print axioms enough_loss
#print axioms first_stop

end Arxiv.«2612.03591».Threshold
