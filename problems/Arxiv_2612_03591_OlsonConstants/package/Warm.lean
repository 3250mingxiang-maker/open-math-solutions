/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Ambient

/-!
# Starting a deletion chain without a small-group hypothesis

The estimate 4d ≥ min(c,2u+4) controls the initial growth of
the complement. Here c is the remaining number of terms, d the
guaranteed loss, and u the cumulative loss.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Growth

open Finset Support Moment

theorem half_initial {b x : ℝ} (hb : 1 ≤ b) (fit : 2*b ≤ x) :
    b/2 ≤ initialRate b x := by
  unfold initialRate
  apply le_min
  · linarith
  · have h : b*(b-1)/(x-1) ≤ b/2 := by
      rw [div_le_iff₀ (by linarith : 0 < x-1)]
      nlinarith [mul_le_mul_of_nonneg_left fit (show 0 ≤ b by linarith)]
    linarith

theorem four_rate {b x v : ℕ} (hb : 1 ≤ b) (fit : 2*b ≤ x) :
    2*b ≤ 4*required b x v := by
  have h := half_initial (b := (b:ℝ)) (x := x) (by exact_mod_cast hb) (by exact_mod_cast fit)
  have hi : ⌈initialRate b x⌉₊ ≤ required b x v := by
    unfold required
    rw [ite_eq_left fit]
    exact le_max_right _ _
  have hd := h.trans ((Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr hi))
  exact_mod_cast (show 2*(b:ℝ) ≤ 4*required b x v by linarith)

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {C : Finset G}

theorem first_loss (hf : IsZeroSumFree C) (hc : 2 ≤ C.card)
    (gen : AddSubgroup.closure (C : Set G) = ⊤)
    {u : ℕ} (rem : u+(sums C id).card ≤ Fintype.card G) :
    ∃ g ∈ C, ∃ d : ℕ, d+(sums (C.erase g) id).card ≤ (sums C id).card ∧
      min C.card (2*u+4) ≤ 4*d := by
  let b := min ((C.card+1)/2) (u+2)
  have hb : 1 ≤ b := by unfold b; omega
  have cap : ∀ H : Finset G, 0 ∈ H → Subclosed H → H.card < C.card →
      (C ∩ H).card ≤ C.card := fun _ _ _ _ => card_le_card inter_subset_left
  have fit : 2*b ≤ width C C.card := by unfold b width; omega
  have lo : b+2 ≤ (sums C id).card := by
    have := linear_support hf
    unfold b
    omega
  have hi : b+(sums C id).card ≤ Fintype.card G+2 := by unfold b; omega
  have inv : (involutions C).card ≤ C.card := card_le_card (filter_subset _ _)
  obtain ⟨g,hg,h⟩ := guaranteed_deletion hf hc gen inv cap hb lo hi
  refine ⟨g,hg,_,h,le_trans ?_ (four_rate hb fit)⟩
  unfold b
  omega

def Warm (j c u : ℕ) : Prop := c ≤ 2*u+4 ∨ j*j + 2*j ≤ 8*u

theorem advance {j c u d : ℕ} (h : Warm j c u) (gain : min c (2*u+4) ≤ 4*d) :
    c ≤ 2*u+4 ∨ (j+1)*(j+1)+2*(j+1) ≤ 8*(u+d) := by
  by_cases hs : c ≤ 2*u+4
  · exact Or.inl hs
  have hu := h.resolve_left hs
  rw [min_eq_right (by omega : 2*u+4 ≤ c)] at gain
  right
  nlinarith [show 2*j ≤ j*j+1 by nlinarith]

theorem warm_step {j c u d : ℕ} (h : Warm j c u) (gain : min c (2*u+4) ≤ 4*d) :
    Warm (j+1) (c-1) (u+d) := by
  exact (advance h gain).imp_left (by omega)

theorem potential_start (m : ℕ) (hm : 1 ≤ m) :
    m*m ≤ 16*0+2*(m-1)*(m-1)+2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  nlinarith [show 2*k ≤ k*k+1 by nlinarith]

theorem potential_step {m j c u d : ℕ} (hc : 2 ≤ c) (eq : j+c=m)
    (h : Warm j c u) (gain : min c (2*u+4) ≤ 4*d)
    (bound : m*m ≤ 16*u+2*(c-1)*(c-1)+2) :
    m*m ≤ 16*(u+d)+2*(c-1-1)*(c-1-1)+2 := by
  have he : c = (c-1-1)+2 := by omega
  let k := c-1-1
  have hk : c = k+2 := he
  rw [show c-1-1=k from rfl]
  rw [show c-1=k+1 by omega] at bound
  rcases advance h gain with low|high
  · rw [min_eq_left low] at gain
    nlinarith
  · have hm : m = j+2+k := by omega
    rw [hm]
    have hh : 2*(j+2)*k ≤ (j+2)*(j+2)+k*k := by
      exact_mod_cast (show 2*((j:ℤ)+2)*k ≤ (j+2)*(j+2)+(k:ℤ)*k by
        nlinarith [sq_nonneg ((j:ℤ)+2-k)])
    nlinarith

#print axioms half_initial
#print axioms four_rate
#print axioms first_loss
#print axioms advance
#print axioms warm_step
#print axioms potential_start
#print axioms potential_step

end Arxiv.«2612.03591».Growth
