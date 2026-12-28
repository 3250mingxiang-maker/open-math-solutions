/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PairPalette

/-!
# A missing partner unless every element doubles to the same value
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S : Finset G} {k : ℕ}

def Varied (A : Finset G) := ∃ a ∈ A, ∃ b ∈ A, a+a ≠ b+b

theorem imperfect (size : 3 ≤ A.card) (varied : Varied A) :
    ∃ z ∈ colours A, ∃ y ∈ A, y ∉ ends A z := by
  by_contra! all
  obtain ⟨a,ha,b,hb,ne⟩ := varied
  have ab : a ≠ b := fun h => by exact ne (by rw [h])
  have aux : ((A.erase a).erase b).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩),card_erase_of_mem ha]
    omega
  obtain ⟨c,hc⟩ := aux
  obtain ⟨cb,ca⟩ := mem_erase.mp hc
  let d := a+c-b
  have hd : d ∈ A := (mem_erase.mp (mem_filter.mp (all _ (mem_colours.mpr
    ⟨a,ha,c,ca,rfl⟩) _ hb)).2).2
  have da : d ≠ a := by
    intro h
    apply cb
    calc
      c = d-a+b := by unfold d; abel
      _ = b := by rw [h]; simp
  have he : a+d-c ∈ A := (mem_erase.mp (mem_filter.mp (all _ (mem_colours.mpr
    ⟨a,ha,d,mem_erase.mpr ⟨da,hd⟩,rfl⟩) _ (mem_erase.mp ca).2)).2).2
  have eq : b+(a+d-c) = a+a := by unfold d; abel
  have bad : a+d-c ≠ b := fun h => ne (eq.symm.trans (congrArg (b+·) h))
  have colour := mem_colours.mpr ⟨b,hb,_,mem_erase.mpr ⟨bad,he⟩,eq⟩
  exact (mem_erase.mp (mem_filter.mp (all _ colour _ ha)).2).1 (by abel)

#print axioms imperfect

end Arxiv.«2612.03591».Matchings
