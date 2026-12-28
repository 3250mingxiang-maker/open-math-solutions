/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RangeStep

/-!
# The finite support calculation within a single range
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bracket

open Finset Support Growth Fifth

/-- Start just before size lo. Only a loss of generation requires an
    earlier bound, and then the remaining size is strictly below lo. -/
def Through (d lo : ℕ) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] (B : Finset E),
    B.card < lo → IsZeroSumFree B → 505*B.card*B.card ≤ 1000*(sums B id).card+d

def requirement (d c : ℕ) : ℕ := (505*c*c+999-d)/1000

def lower (d c : ℕ) : ℕ := max (fifthFloor c) (requirement d c)

/-- The input r is one less than the current size. -/
def scan (d t : ℕ) : ℕ → ℕ → Bool
  | 0,u => decide (t ≤ u+2)
  | r+1,u => decide (t ≤ u+fifthFloor (r+2)) ||
    (decide (t ≤ u+2*lower d (r+1)) && scan d t r (u+cost (r+2) u))

variable {d t lo c u : ℕ}

theorem scan_step (hc : 2 ≤ c) (test : scan d t (c-1) u = true) :
    t ≤ u+fifthFloor c ∨
    t ≤ u+2*lower d (c-1) ∧ scan d t (c-1-1) (u+cost c u) = true := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, c = r+2 := ⟨c-2,by omega⟩
  change scan d t (r+1) u = true at test
  rw [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
  exact test

theorem low_start (base : 305*(lo-1)*(lo-1) ≤ d) : Through d lo := by
  intro E _ _ _ B h hb
  have lt : B.card ≤ lo-1 := by omega
  nlinarith [Nat.mul_le_mul lt lt,support_fifth hb]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem earlier (prior : Through d lo) (hf : IsZeroSumFree C) (size : C.card < lo) :
    lower d C.card ≤ (sums C id).card := by
  have h := prior G C size hf
  unfold lower requirement
  rw [mul_assoc 505] at h ⊢
  exact max_le (floor_le hf) (by omega)

theorem erase_scan (prior : Through d lo) (hf : IsZeroSumFree C)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (cl : 1 ≤ C.card) (cu : C.card ≤ lo) (hi : (involutions C).card ≤ 8)
    (rem : u+(sums C id).card ≤ Fintype.card G)
    (test : scan d t (C.card-1) u = true) :
    t ≤ u+(sums C id).card := by
  induction C using Finset.strongInductionOn generalizing u with
  | _ C ih =>
    by_cases h₂ : 2 ≤ C.card
    case neg =>
      have hm := linear_support hf
      rw [show C.card-1=0 by omega,scan,decide_eq_true_eq] at test
      omega
    rcases scan_step h₂ test with done|⟨bound,step⟩
    · exact done.trans (Nat.add_le_add_left (floor_le hf) _)
    obtain ⟨x,hx,loss⟩ := pay hf h₂ gen hi rem
    have hf' : IsZeroSumFree (C.erase x) := fun _ h => hf _ (h.trans (erase_subset _ _))
    have he := card_erase_of_mem hx
    by_cases next : AddSubgroup.closure (C.erase x : Set G) = ⊤
    · have hI : involutions (C.erase x) ⊆ involutions C :=
        filter_subset_filter _ (erase_subset _ _)
      have h := ih _ (erase_ssubset hx) hf' next (by omega) (by omega)
        ((card_le_card hI).trans hi) (u := u+cost C.card u) (by omega) (by rwa [he])
      omega
    · have hd := proper_halving hx gen next
      have hp := earlier prior hf' (by omega)
      rw [he] at hp
      omega

#print axioms scan_step
#print axioms low_start
#print axioms earlier
#print axioms erase_scan

end Arxiv.«2612.03591».Bracket
