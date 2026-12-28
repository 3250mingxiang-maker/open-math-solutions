/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Packed
public import Profile

/-!
# Detecting exponent two without enumerating its subsets

The numerical test checks the negation table on labels. When every element
is its own negative, the involution bound rules out the target size.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Packed

open Finset Support Growth

def allTwo (f : List ℕ) :=
  (List.range f.prod).all fun x => subIndex f 0 x == x

def quick (f : List ℕ) (b k : ℕ) :=
  (allTwo f && f.prod < 2^k) || check f b k

variable {G : Type*} [AddCommGroup G] [Fintype G] {f : List ℕ} {b k : ℕ}

theorem by_two (h : Labels f G) (size : f.prod = Fintype.card G) (inv : allTwo f = true)
    (lt : f.prod < 2^k) (A : Finset G) (hA : A.card = k) : ¬ IsZeroSumFree A := by
  classical
  intro hf
  have hn : ∀ x : G, x = -x := by
    intro x
    have eq := beq_iff_eq.mp (List.all_eq_true.mp inv _ (List.mem_range.mpr (h.finite x)))
    apply h.injective
    rw [← zero_sub,h.sub,h.zero,eq]
  have eq : involutions A = A := filter_true_of_mem (fun x _ => hn x)
  have hu := involution_budget hf
  rw [eq,hA,Nat.sub_self,zero_add,mul_one] at hu
  exact lt.not_ge ((hu.trans (card_le_univ _)).trans_eq size.symm)

theorem checked_quick (h : Labels f G) (size : f.prod = Fintype.card G)
    (proof : quick f b k = true) (A : Finset G) (hA : A.card = k) : ¬IsZeroSumFree A := by
  unfold quick at proof
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at proof
  rcases proof with ⟨i,l⟩|p
  · exact by_two h size i l A hA
  exact packed_checked h p A hA

#print axioms by_two
#print axioms checked_quick

end Arxiv.«2612.03591».Exhaust.Packed
