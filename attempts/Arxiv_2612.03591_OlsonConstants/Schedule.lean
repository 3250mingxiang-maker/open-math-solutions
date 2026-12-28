/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Ambient

/-!
# Conditional proof of the initial support recurrence

This isolates two inputs requiring external verification, the lower bounds
in groups of order at most 128 and a finite table of numerical inequalities.
No step of the erasure chain is assumed.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support

universe u

def smallValue (c : ℕ) : ℕ :=
  if c = 0 then 1 else c*c/2 + if c = 4 ∨ c = 7 then 1 else 2

def SmallProfile : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Fintype E] [DecidableEq E], Fintype.card E ≤ 128 →
    ∀ A : Finset E, IsZeroSumFree A → smallValue A.card ≤ (sums A id).card

def Prior (Y : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Fintype E] [DecidableEq E],
    ∀ A : Finset E, A.card < m → IsZeroSumFree A → Y A.card ≤ (sums A id).card

def Capacity (Y : ℕ → ℕ) (h a : ℕ) : Prop :=
  ∀ j : ℕ, 2*j ≤ h → Y j ≤ h → (h ≤ 128 → smallValue j ≤ h) → j ≤ a

def smaller (Y U : ℕ → ℕ) (m c : ℕ) : ℕ :=
  if c = m then 2 else min (U c+2) (Y c-2)

noncomputable def stepValue (c I a b : ℕ) : ℕ :=
  let x := 2*c+1-min c I
  required b x (slope x a)

/-- For fixed m, U c is the cumulative loss guarantee on arriving at size c.
Z bounds the desired support before using the trivial improvement by one. -/
structure Schedule (Y : ℕ → ℕ) (m : ℕ) where
  U : ℕ → ℕ
  a : ℕ → ℕ
  I : ℕ
  Z : ℕ
  start : U m = 0
  budget : ∀ j ≤ m, 2^j * (m-j+1) < Z → j ≤ I
  floor : ∀ c, 2 ≤ c → c < m → 4 ≤ Y c
  cap : ∀ c, 2 ≤ c → c ≤ m → Capacity Y (c-1) (a c)
  update : ∀ c, 2 ≤ c → c ≤ m →
    U (c-1) ≤ U c + stepValue c I (a c) (smaller Y U m c)
  proper : ∀ c, 2 ≤ c → c ≤ m → Z ≤ U c + 2*Y (c-1)
  last : Z ≤ U 1 + 2
  target : Y m ≤ max Z (Y (m-1)+1)

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C A : Finset G} {m : ℕ} {Y : ℕ → ℕ}

theorem capacity_bound (small : SmallProfile.{u}) (prior : Prior.{u} Y m)
    (hf : IsZeroSumFree C) (hc : C.card ≤ m)
    {a : ℕ} (test : Capacity Y (C.card-1) a)
    (H : Finset G) (hz : 0 ∈ H) (hs : Subclosed H) (lt : H.card < C.card) :
    (C ∩ H).card ≤ a := by
  let L := subgroup H hz hs
  let : Fintype L := Fintype.ofFinite L
  have size : Fintype.card L = H.card := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_coe_finset H
  have sub : ((C ∩ H : Finset G) : Set G) ⊆ L := fun _ hx => (mem_inter.mp hx).2
  have hf' : IsZeroSumFree (C ∩ H) := fun _ h => hf _ (h.trans inter_subset_left)
  obtain ⟨B,he,hb,_,_⟩ := restrict_to L sub hf'
  rw [← he]
  have hh := half_order hb
  have hM := card_le_univ (sums B id)
  have hp := prior L B (by omega) hb
  apply test _ (by omega) (by omega)
  intro h
  exact (small L (by omega) B hb).trans (by omega)

theorem side_lower (prior : Prior.{u} Y m) (s : Schedule Y m)
    (hf : IsZeroSumFree C) (cl : 2 ≤ C.card) (cu : C.card ≤ m)
    (rem : s.U C.card + (sums C id).card ≤ Fintype.card G) :
    1 ≤ smaller Y s.U m C.card ∧
    smaller Y s.U m C.card + 2 ≤ (sums C id).card ∧
    smaller Y s.U m C.card + (sums C id).card ≤ Fintype.card G + 2 := by
  unfold smaller
  split
  · have := four_sums hf cl
    omega
  · have h := prior G C (by omega) hf
    have h₀ := s.floor C.card cl (by omega)
    omega

/-- Given enough room for the guaranteed previous losses, it remains to
account either for another loss in the same group or for doubling. -/
theorem erase_chain (small : SmallProfile.{u}) (prior : Prior.{u} Y m)
    (s : Schedule Y m) (hf : IsZeroSumFree C)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (cl : 1 ≤ C.card) (cu : C.card ≤ m) (hi : (involutions C).card ≤ s.I)
    (rem : s.U C.card + (sums C id).card ≤ Fintype.card G) :
    s.Z ≤ s.U C.card + (sums C id).card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases c₂ : 2 ≤ C.card
    case neg =>
      have he : C.card = 1 := by omega
      have hm := linear_support hf
      have hl := s.last
      rw [he]
      omega
    obtain ⟨hb,h₁,h₂⟩ := side_lower prior s hf c₂ cu rem
    have cap := capacity_bound small prior hf cu (s.cap _ c₂ cu)
    obtain ⟨x,hx,loss⟩ := guaranteed_deletion hf c₂ gen hi cap hb h₁ h₂
    have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have he := card_erase_of_mem hx
    by_cases next : AddSubgroup.closure (C.erase x : Set G) = ⊤
    · have hI : involutions (C.erase x) ⊆ involutions C :=
        filter_subset_filter _ (erase_subset _ _)
      have hu := s.update C.card c₂ cu
      change stepValue C.card s.I (s.a C.card) (smaller Y s.U m C.card) +
        (sums (C.erase x) id).card ≤ (sums C id).card at loss
      have cost : s.U (C.erase x).card + (sums (C.erase x) id).card ≤
          s.U C.card + (sums C id).card := by
        rw [he]
        omega
      exact (ih _ (erase_ssubset hx) hf' next (by omega) (by omega)
        ((card_le_card hI).trans hi) (cost.trans rem)).trans cost
    · have hd := proper_halving hx gen next
      have hp := s.proper C.card c₂ cu
      have hy := prior G (C.erase x) (by omega) hf'
      rw [he] at hy
      omega

theorem schedule_generating (small : SmallProfile.{u}) (prior : Prior.{u} Y m)
    (s : Schedule Y m) (hf : IsZeroSumFree A) (gen : AddSubgroup.closure (A : Set G) = ⊤)
    (he : A.card = m) (hm : 2 ≤ m) :
    Y m ≤ (sums A id).card := by
  have inc : Y (m-1)+1 ≤ (sums A id).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    have h₁ := strict_growth hf hx
    have h₂ : (A.erase x).card = m-1 := by rw [card_erase_of_mem hx,he]
    have hf' : IsZeroSumFree (A.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have hy := prior G (A.erase x) (by omega) hf'
    rw [h₂] at hy
    omega
  refine s.target.trans (max_le ?_ inc)
  by_contra! h
  have hi : (involutions A).card ≤ s.I := by
    have e := involution_budget hf
    rw [he] at e
    apply s.budget _ _ (e.trans_lt h)
    rw [← he]
    exact card_le_card (filter_subset _ _)
  have start : s.U A.card = 0 := by rw [he,s.start]
  have hz := erase_chain small prior s hf gen (by omega) he.le hi
    (by rw [start,zero_add]; exact card_le_univ _)
  omega

theorem schedule_step (small : SmallProfile.{u}) (prior : Prior.{u} Y m)
    (s : Schedule Y m) (hf : IsZeroSumFree A) (he : A.card = m) (hm : 2 ≤ m) :
    Y m ≤ (sums A id).card := by
  let L := AddSubgroup.closure (A : Set G)
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨B,hsize,hb,hM,hgen⟩ := restrict_to L AddSubgroup.subset_closure hf
  exact (schedule_generating small prior s hb (hgen le_rfl) (hsize.trans he) hm).trans hM

theorem schedule_profile (small : SmallProfile.{u}) (Y : ℕ → ℕ) (limit : ℕ)
    (base₀ : Y 0 = 1) (base₁ : Y 1 = 2) (base₂ : Y 2 = 4)
    (rows : ∀ m, 3 ≤ m → m ≤ limit → Nonempty (Schedule Y m)) :
    Prior.{u} Y (limit+1) := by
  intro E _ _ _ B he hb
  suffices ∀ m : ℕ, m ≤ limit → ∀ (E : Type u) [AddCommGroup E] [Fintype E] [DecidableEq E],
      ∀ A : Finset E, A.card = m → IsZeroSumFree A → Y m ≤ (sums A id).card from
    this B.card (by omega) E B rfl hb
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F _ _ _ A he hf
    by_cases h : 3 ≤ m
    · have hp : Prior.{u} Y m := by
        intro D _ _ _ C hc hfree
        exact ih C.card hc ((le_of_lt hc).trans hm) D C rfl hfree
      exact schedule_step small hp (rows m h hm).some hf he (by omega)
    have h₁ := linear_support hf
    have low : 0 ≤ m := Nat.zero_le _
    interval_cases m
    · rw [base₀]
      omega
    · rw [base₁]
      omega
    · rw [base₂]
      exact four_sums hf (by omega)

#print axioms capacity_bound
#print axioms side_lower
#print axioms erase_chain
#print axioms schedule_generating
#print axioms schedule_step
#print axioms schedule_profile

end Arxiv.«2612.03591».Growth
