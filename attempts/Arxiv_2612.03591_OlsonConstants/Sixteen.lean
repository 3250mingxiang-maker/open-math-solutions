/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Fifteen
public import Strip
public import CurveLower

/-!
# An improved bound on the height-zero set for kernel orders through 249
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

open Fifth

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G}

theorem sixteen_budget (i : ℕ) (lim : i ≤ 16) (small : 2^i*(16-i+1) < 58) : i ≤ 3 := by
  interval_cases i <;> norm_num at *

theorem sixteen_support (ha : IsZeroSumFree A) (eq : A.card = 16) :
    58 ≤ (sums A id).card := by
  let L := AddSubgroup.closure (A : Set G)
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨C,size,hc,num,gen⟩ := restrict_to L AddSubgroup.subset_closure ha
  have h := size.trans eq
  by_contra! small
  have cost := involution_budget hc
  rw [h] at cost
  have hj := sixteen_budget (involutions C).card
    ((card_le_card (filter_subset _ _)).trans h.le) (by omega)
  have bound := fifth_chain (m := 17) (fun D _ hd => support_fifth hd) hc (gen le_rfl)
    (by omega) (by omega) hj (u := 0) (by simpa using card_le_univ (sums C id))
    (by rw [h]; decide +kernel)
  omega


def interimCap (h : ℕ) : ℕ :=
  if h ≤ 57 then min (headCap h) (if h ≤ 51 then 14 else 15) else headCap h

def betterCap (h : ℕ) : ℕ :=
  min (interimCap h) (if h < 250 then Tariffs.capacityAt (h+1) else h)

theorem better_half {h : ℕ} : 2*betterCap h ≤ h := by
  have := capped_half h
  have small : betterCap h ≤ interimCap h := min_le_left _ _
  unfold interimCap at small
  split_ifs at small <;> omega

theorem smallValue_mono {a b : ℕ} (lo : 1 ≤ a) (hi : a ≤ b) : smallValue a ≤ smallValue b := by
  rcases hi.eq_or_lt with eq | lt
  · rw [eq]
  have d := Nat.mul_le_mul (show a+1 ≤ b from lt) (show a+1 ≤ b from lt)
  have : a*a+3 ≤ b*b := by nlinarith
  unfold smallValue
  split_ifs <;> omega

open Tariffs

theorem trial_cap (ha : IsZeroSumFree A) {h : ℕ} (pos : 0 < h) (top : h < 250)
    (bound : KernelBounds h A.card) (limit : (sums A id).card ≤ h) :
    A.card ≤ capacityAt (h+1) := by
  by_contra! high
  obtain ⟨D,sub,count⟩ := exists_subset_card_eq high
  change D.card = capacityAt (h+1)+1 at count
  have free : IsZeroSumFree D := fun _ hp => ha _ (hp.trans sub)
  have le := card_le_card sub
  obtain ⟨half,_,short⟩ := bound
  have prev := proposed_prior G D (by omega) free
  have small := (prev.trans (card_le_card (sums_mono sub))).trans limit
  have hv := smallValue_mono (a := D.card) (by omega) le
  have test := all_slots (m := h+1) (by omega) (by omega)
  simp only [slotTest,decide_eq_true_eq] at test
  rw [count] at hv small
  omega

theorem better_kernel (ha : IsZeroSumFree A) {h : ℕ}
    (bound : KernelBounds h A.card) (limit : (sums A id).card ≤ h) :
    A.card ≤ betterCap h := by
  have high := capped bound
  have sq := bound.2.1
  refine le_min ?_ ?_
  case refine_2 =>
    have half := bound.1
    split
    · by_cases hz : 0 < h
      · exact trial_cap ha hz (by omega) bound limit
      · omega
    · omega
  unfold interimCap
  split
  case isFalse => exact high
  case isTrue small =>
    have short : A.card ≤ 16 := by nlinarith
    have fifteen : A.card ≤ 15 := by
      by_contra! bad
      have := sixteen_support ha (by omega)
      omega
    refine le_min high ?_
    split
    · by_contra! bad
      have := fifteen_support ha (by omega)
      omega
    · exact fifteen

theorem oriented_cap {q : ℕ} {p : G →+ ZMod q} {f : G → G × ℤ}
    (ha : IsZeroSumFree A) (align : Oriented A p f) :
    zeros A f ≤ betterCap (Nat.card p.ker) := by
  let L := p.ker
  let : Fintype L := Fintype.ofFinite L
  let I := A.filter (fun i => (f i).2 = 0)
  have hf : IsZeroSumFree I := fun _ h => ha _ (h.trans (filter_subset _ _))
  have sub : (I : Set G) ⊆ L := by
    intro i hi
    obtain ⟨h,hz⟩ := mem_filter.mp hi
    change p i = 0
    rw [← align.2.2.1 i h hz,align.1 i h,hz,Int.cast_zero]
  obtain ⟨B,he,hb,_,_⟩ := restrict_to L sub hf
  have hcard : Fintype.card L = Nat.card p.ker := Nat.card_eq_fintype_card.symm
  have cap := better_kernel hb (show KernelBounds (Fintype.card L) B.card from kernel_size hb)
    (card_le_univ _)
  rw [hcard,he] at cap
  exact cap

#print axioms sixteen_budget
#print axioms sixteen_support
#print axioms better_half
#print axioms smallValue_mono
#print axioms trial_cap
#print axioms better_kernel
#print axioms oriented_cap

end Arxiv.«2612.03591».Threshold
