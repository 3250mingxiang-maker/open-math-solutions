/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Rate

/-!
# An integral deletion bound using only the first ball
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fifth

open Finset Support Moment Growth

def charge (x b : ℕ) : ℕ :=
  max ((b+1)/2) (min ((x+4)/4) (b-b*(b-1)/(x-1)))

def debit (I c u : ℕ) : ℕ :=
  let x := 2*c+1-min c I
  charge x (min (u+2) (x/2))

variable {b x d v I c u : ℕ}

theorem integer_initial (hb : 1 ≤ b) (fit : 2*b ≤ x)
    (le : initialRate b x ≤ d) : min ((x+4)/4) (b-b*(b-1)/(x-1)) ≤ d := by
  unfold initialRate at le
  rcases min_le_iff.mp le with h|h
  · apply min_le_of_left_le
    have he : x+1 ≤ 4*d := by exact_mod_cast (show (x : ℝ)+1 ≤ 4*d by linarith)
    omega
  · refine min_le_of_right_le ?_
    by_cases hd : b ≤ d
    · exact (Nat.sub_le _ _).trans hd
    have lx : 1 ≤ x := by omega
    have hx : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    rw [sub_le_comm,le_div_iff₀ (by linarith : (0 : ℝ) < x-1)] at h
    have he : (b-d)*(x-1) ≤ b*(b-1) := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_mul,Nat.cast_sub (le_of_not_ge hd),Nat.cast_sub lx,
        Nat.cast_mul,Nat.cast_sub hb,Nat.cast_one]
      exact h
    have := (Nat.le_div_iff_mul_le (by omega : 0 < x-1)).mpr he
    omega

theorem charge_le (hb : 1 ≤ b) (fit : 2*b ≤ x) :
    charge x b ≤ required b x v := by
  have hi : ⌈initialRate b x⌉₊ ≤ required b x v := by
    unfold required
    rw [ite_eq_left fit]
    exact le_max_right _ _
  have step := integer_initial hb fit (Nat.ceil_le.mp hi)
  have := four_rate (v := v) hb fit
  unfold charge
  omega

theorem debit_rate (I c u : ℕ) :
    min (u+2) (c-I/2) ≤ 2*debit I c u := by
  unfold debit charge
  dsimp
  omega

variable {G : Type} [AddCommGroup G] [DecidableEq G] {C : Finset G}

theorem pair_linear (hf : IsZeroSumFree C) (hc : 2 ≤ C.card) :
    C.card+2 ≤ (sums C id).card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases he : C.card = 2
    · have := four_sums hf hc
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < C.card)
    have hu := card_erase_of_mem hx
    have hd := ih _ (erase_ssubset hx) (fun _ h => hf _ (h.trans (erase_subset _ _))) (by omega)
    have := strict_growth hf hx
    omega

theorem one_debit [Fintype G] (hf : IsZeroSumFree C) (hc : 2 ≤ C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    (inv : (involutions C).card ≤ I) (rem : u+(sums C id).card ≤ Fintype.card G) :
    ∃ g ∈ C, debit I C.card u + (sums (C.erase g) id).card ≤ (sums C id).card := by
  let x := width C I
  let b := min (u+2) (x/2)
  have room := pair_linear hf hc
  have hb : 1 ≤ b := by unfold b x width; omega
  have cap : ∀ H : Finset G, 0 ∈ H → Subclosed H → H.card < C.card →
      (C ∩ H).card ≤ C.card := fun _ _ _ _ => card_le_card inter_subset_left
  obtain ⟨g,hg,gain⟩ := guaranteed_deletion hf hc gen inv cap hb
    (by unfold b x width; omega) (by unfold b; omega)
  have h := charge_le (x := x) (v := slope x C.card) hb (by unfold b; omega)
  exact ⟨g,hg,(Nat.add_le_add_right h _).trans gain⟩

#print axioms integer_initial
#print axioms charge_le
#print axioms debit_rate
#print axioms pair_linear
#print axioms one_debit

end Arxiv.«2612.03591».Fifth
