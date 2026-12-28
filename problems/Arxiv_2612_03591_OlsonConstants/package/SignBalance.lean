/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Partial

/-!
# Sign characters with prescribed values on a free set

Given a free set D of binary vectors, first take a character negative on
all of D. Flip its values there. Multiplication by this sign vector changes
the number of negative entries of every character trivial on D to at most
half the group order minus the size of D.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Parity

open Finset

abbrev V (I : Type*) := I → ZMod 2

variable {I : Type*} (K : Type*) [Field K]

def sign (x : ZMod 2) : K := if x = 0 then 1 else -1

def chi (t : Finset I) (x : V I) : K := ∏ i ∈ t, sign K (x i)

variable {K}

theorem chi_add (t : Finset I) (x y : V I) :
    chi K t (x+y) = chi K t x * chi K t y := by
  have mul (a b : ZMod 2) : sign K (a+b) = sign K a * sign K b := by
    have tr : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases tr a with rfl | rfl <;> rcases tr b with rfl | rfl <;>
      simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]
  simp only [chi,Pi.add_apply,mul,prod_mul_distrib]

theorem chi_sq (t : Finset I) (x : V I) : chi K t x ^ 2 = 1 := by
  rw [chi, ← prod_pow]
  exact prod_eq_one (fun _ _ => by unfold sign; split <;> simp)

theorem chi_sum {J : Type*} (t : Finset I) (B : Finset J) (x : J → V I) :
    chi K t (∑ j ∈ B, x j) = ∏ j ∈ B, chi K t (x j) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [chi,sign]
  | @insert a B ha ih => rw [sum_insert ha,chi_add,prod_insert ha,ih]

theorem chi_nsmul (t : Finset I) (x : V I) (n : ℕ) :
    chi K t (n • x) = chi K t x ^ n := by
  induction n with
  | zero => simp [chi,sign]
  | succ n ih => rw [succ_nsmul,chi_add,ih,pow_succ]

variable [Fintype I]

theorem orthogonal {x : V I} (hx : x ≠ 0) :
    (∑ t ∈ (univ : Finset I).powerset, chi K t x) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  rw [show (∑ t ∈ (univ : Finset I).powerset, chi K t x) =
    ∏ i, (1 + sign K (x i)) by rw [prod_one_add]; rfl]
  exact prod_eq_zero (mem_univ i) (by simp [sign, show x i ≠ 0 from hi])

theorem on_free (D : Finset (V I)) (hf : IsZeroSumFree D) (z : K) :
    (∑ t ∈ (univ : Finset I).powerset, ∏ x ∈ D, (1 + z*chi K t x)) =
      (2 : K) ^ Fintype.card I := by
  simp only [prod_one_add,prod_mul_distrib]
  rw [sum_comm,sum_eq_single_of_mem ∅ (empty_mem_powerset D)]
  · simp
  intro B hB hne
  simp only [← chi_sum (x := fun x => x), ← mul_sum]
  rw [orthogonal (hf B (mem_powerset.mp hB) (nonempty_iff_ne_empty.mpr hne)),mul_zero]

variable (K)

def factor (D : Finset (V I)) (t : Finset I) : K :=
  ∏ x ∈ D, (1 + chi K t x)

variable {K}

theorem constant_mass (D : Finset (V I)) (hf : IsZeroSumFree D) :
    (∑ t ∈ (univ : Finset I).powerset, factor K D t) = (2 : K) ^ Fintype.card I := by
  simpa [factor] using on_free D hf (1 : K)

theorem filtered_mass (D : Finset (V I)) (y : V I)
    (hy : ∀ B ⊆ D, (∑ x ∈ B, x) + y ≠ 0) :
    (∑ t ∈ (univ : Finset I).powerset, factor K D t * chi K t y) = 0 := by
  simp only [factor,prod_one_add,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun B hB => ?_
  simpa only [chi_add,chi_sum] using
    (orthogonal (K := K) (hy B (mem_powerset.mp hB)))

theorem reverse_char (D : Finset (V I)) (h2 : (2 : K) ≠ 0) (hf : IsZeroSumFree D) :
    ∃ t : Finset I, ∀ x ∈ D, chi K t x = -1 := by
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero
    ((on_free D hf (-1 : K)).trans_ne (pow_ne_zero _ h2))
  refine ⟨t,fun x hx => (sq_eq_one_iff.mp (chi_sq (K := K) t x)).resolve_left ?_⟩
  intro he
  exact ht (prod_eq_zero hx (by simp [he]))

omit [Fintype I] in
theorem trivial_char (D : Finset (V I)) (t : Finset I) (ht : factor K D t ≠ 0)
    (x : V I) (hx : x ∈ D) : chi K t x = 1 := by
  apply (sq_eq_one_iff.mp (chi_sq t x)).resolve_right
  intro he
  exact ht (prod_eq_zero hx (by simp [he]))

variable [DecidableEq I]

private theorem half_bound [DecidableEq K] (h2 : (2 : K) ≠ 0) (a t : Finset I) :
    2 * (univ.filter (fun x : V I => chi K a x * chi K t x = -1)).card ≤
      Fintype.card (V I) := by
  let p (x : V I) := chi K a x * chi K t x = -1
  have hi : (univ.filter p).card ≤ (univ.filter (fun x => ¬p x)).card := by
    by_cases he : (univ.filter p).Nonempty
    · obtain ⟨y,hy⟩ := he
      refine card_le_card_of_injOn (fun x => x+y) ?_
        (fun _ _ _ _ h => add_right_cancel h)
      intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have hx' : p x := (mem_filter.mp hx).2
      have hy' : p y := (mem_filter.mp hy).2
      unfold p at *
      rw [chi_add,chi_add,mul_mul_mul_comm,hx',hy']
      simp only [neg_mul_neg,one_mul]
      intro hn
      exact h2 (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp hn)
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
      exact Nat.zero_le _
  have ht := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at ht
  change 2 * (univ.filter p).card ≤ _
  omega

variable (K) [DecidableEq K]

def flip (D : Finset (V I)) (a : Finset I) (x : V I) : K :=
  if x ∈ D then 1 else chi K a x

def charged (D : Finset (V I)) (a t : Finset I) : Finset (V I) :=
  univ.filter fun x => flip K D a x * chi K t x = -1

variable {K}

omit [DecidableEq K] [DecidableEq I] in
theorem flip_sq (D : Finset (V I)) (a : Finset I) (x : V I) :
    (flip K D a x)^2 = 1 := by
  unfold flip
  split
  · simp
  · exact chi_sq _ _

theorem charge_bound (D : Finset (V I)) (h2 : (2 : K) ≠ 0) (a t : Finset I)
    (ha : ∀ x ∈ D, chi K a x = -1) (ht : factor K D t ≠ 0) :
    2 * ((charged K D a t).card + D.card) ≤ Fintype.card (V I) := by
  let S := univ.filter (fun x : V I => chi K a x * chi K t x = -1)
  have hs : D ⊆ S := fun x hx => mem_filter.mpr
    ⟨mem_univ _, by rw [ha _ hx,trivial_char D t ht _ hx,mul_one]⟩
  have hh : charged K D a t ⊆ S \ D := by
    intro x hx
    have he := (mem_filter.mp hx).2
    by_cases hd : x ∈ D
    · rw [flip,ite_eq_left hd,trivial_char D t ht _ hd,one_mul] at he
      exact False.elim (h2 (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp he))
    · rw [flip,ite_eq_right hd] at he
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hd⟩
  have h := card_sdiff_add_card_eq_card hs
  have hbound : 2*S.card ≤ Fintype.card (V I) := half_bound h2 a t
  have := card_le_card hh
  omega

#print axioms chi_add
#print axioms chi_sq
#print axioms chi_sum
#print axioms chi_nsmul
#print axioms orthogonal
#print axioms on_free
#print axioms constant_mass
#print axioms filtered_mass
#print axioms reverse_char
#print axioms trivial_char
#print axioms half_bound
#print axioms flip_sq
#print axioms charge_bound

end Arxiv.«2612.03591».Parity
