/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Factors
public import Profile

/-!
# Using the one-factor distinction at the first exceptional order
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Finset Bounds

variable {G : Type*} [AddCommGroup G]

theorem single_label {n : ℕ} [NeZero n] (h : Labels [n] G) : IsAddCyclic G := by
  let φ := fun x => (h.code x : ZMod n)
  have lt (x : G) : h.code x < n := by simpa using h.finite x
  have hs (x y : G) : φ (x-y) = φ x - φ y := by
    unfold φ
    rw [h.sub,subIndex,subIndex,mul_zero,add_zero,Nat.mod_eq_of_lt (lt x),
      Nat.mod_eq_of_lt (lt y),ZMod.natCast_mod,Nat.cast_sub (by have := lt y;omega),
      Nat.cast_add,ZMod.natCast_self,add_zero]
  let ψ : G →+ ZMod n :=
    { toFun := φ
      map_zero' := by simp [φ,h.zero]
      map_add' := by
        intro x y
        have e := hs (x+y) y
        rw [add_sub_cancel_right] at e
        exact (eq_sub_iff_add_eq.mp e).symm }
  apply isAddCyclic_of_injective ψ
  intro x y he
  change φ x = φ y at he
  have eq := congrArg ZMod.val he
  rw [show φ x = (h.code x : ZMod n) from rfl,show φ y = (h.code y : ZMod n) from rfl,
    ZMod.val_natCast_of_lt (lt x),ZMod.val_natCast_of_lt (lt y)] at eq
  exact h.injective eq

theorem extra25 : passes [5,5] 7 = true := by decide +kernel

variable [Fintype G]

theorem noncyclic25 (order : Fintype.card G = 25) (nc : ¬ IsAddCyclic G)
    (A : Finset G) (size : A.card = 7) : ¬IsZeroSumFree A := by
  classical
  obtain ⟨f,h,⟨lab⟩⟩ := find_labels G
  rw [order,show types 25 = [[5,5],[25]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact verified lab extra25 A size
  exact (nc (single_label lab)).elim

theorem test_target (bound : Fintype.card G < 75)
    (checked : testOrder (Fintype.card G) (candidate (Fintype.card G)+1) = true) :
    TargetExcluded G := by
  intro A size
  unfold target at size
  split at size
  · next hit =>
    obtain ⟨⟨_,s,hs,eq⟩,nc⟩ := hit
    have one : s = 1 := by
      by_contra! hn
      have h₂ : 2 ≤ s := by omega
      nlinarith
    subst s
    have order : Fintype.card G = 25 := by omega
    rw [order,show candidate 25 = 7 by decide +kernel] at size
    exact noncyclic25 order nc A size
  · exact check_order rfl checked A size

#print axioms single_label
#print axioms extra25
#print axioms noncyclic25
#print axioms test_target

end Arxiv.«2612.03591».Exhaust
