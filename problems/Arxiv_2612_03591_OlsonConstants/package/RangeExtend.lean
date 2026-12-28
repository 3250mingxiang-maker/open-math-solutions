/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RangeCheck

/-!
# Applying a calculation at the lower end of a range to all its sizes
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bracket

open Finset Support Growth Fifth

variable {d t lo hi : ℕ}

def check (d lo hi : ℕ) : Bool :=
  let t := requirement d hi
  decide (1 ≤ lo ∧ t ≤ 512*(lo-8)) && scan d t (lo-1) 0

theorem eight {i : ℕ} (le : i ≤ lo) (hi : t ≤ 512*(lo-8))
    (lt : 2^i*(lo-i+1) < t) : i ≤ 8 := by
  by_contra! h
  have := inv_mono 9 i lo h le
  have : 2^9*(lo-9+1) < 512*(lo-8) := this.trans_lt (lt.trans_le hi)
  omega

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem at_left (prior : Through d lo) (test : check d lo hi = true)
    (hf : IsZeroSumFree C) (he : C.card = lo) :
    requirement d hi ≤ (sums C id).card := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨hp,inv⟩,pass⟩ := test
  let L := AddSubgroup.closure (C : Set G)
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨B,hsize,hb,hM,hgen⟩ := restrict_to L AddSubgroup.subset_closure hf
  have hB := hsize.trans he
  by_contra! fail
  have hbgt := involution_budget hb
  rw [hB] at hbgt
  have hi' : (involutions B).card ≤ lo := (card_le_card (filter_subset _ _)).trans hB.le
  have lim := eight hi' inv (hbgt.trans_lt (hM.trans_lt fail))
  have hc := erase_scan prior hb (hgen le_rfl) (by omega) hB.le lim (u := 0)
    (by simpa using card_le_univ (sums B id)) (t := requirement d hi) (by rwa [hB])
  omega

theorem stretch (prior : Through d lo) (test : check d lo hi = true) : Through d (hi+1) := by
  intro E _ _ _ A he ha
  by_cases old : A.card < lo
  · exact prior E A old ha
  obtain ⟨C,sub,hc⟩ := exists_subset_card_eq (le_of_not_gt old)
  have hf : IsZeroSumFree C := fun _ h => ha _ (h.trans sub)
  have h := at_left prior test hf hc
  have mon : sums C id ⊆ sums A id := by
    intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_sums.mp hx
    exact mem_sums.mpr ⟨S,hs.trans sub,rfl⟩
  have hl := h.trans (card_le_card mon)
  unfold requirement at hl
  have hi' : A.card ≤ hi := by omega
  have hh : 505*hi*hi ≤ 1000*(sums A id).card+d := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 505 hi') hi').trans hh

#print axioms eight
#print axioms at_left
#print axioms stretch

end Arxiv.«2612.03591».Bracket
