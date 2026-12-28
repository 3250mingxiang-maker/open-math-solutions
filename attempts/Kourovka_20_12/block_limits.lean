/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import join_bound
public import block_checks

/-!
# Kourovka 20.12. At least thirty-five products, the conditional bound and the colored threshold
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {x y u v w : G} {C : Finset G} {A B P Q X Y : Finset Alphabet}
variable {M N : Multiset Alphabet} {m n : ℕ} {S T : List Alphabet} {s t : List ℕ}

theorem lower_d_three (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (h : #(({1,f wx,f wy} : Finset G)*chainThree (f wx) (f wy) v) = 12) :
    35 ≤ #(fiveGrid (f wx) (f wy)*chainThree (f wx) (f wy) v) +
      #(fiveGrid (f wy) (f wx)*chainThree (f wx) (f wy) v) := by
  rw [glue_d_three] at h ⊢
  exact (suffix_separated h block_counts.1).bulk h2 d dThreeLATest dThreeLBTest
    dThreeRATest dThreeRBTest rfl (dThreeCap.limit h2 d (map_one f) v)

theorem lower_d_four (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (h : #(({1,f wx,f wy} : Finset G)*chainFour (f wx) (f wy) v) = 12) :
    35 ≤ #(fiveGrid (f wx) (f wy)*chainFour (f wx) (f wy) v) +
      #(fiveGrid (f wy) (f wx)*chainFour (f wx) (f wy) v) := by
  rw [glue_d_four] at h ⊢
  exact (suffix_separated h block_counts.2.1).bulk h2 d dFourLATest dFourLBTest
    dFourRATest dFourRBTest rfl (dFourCap.limit h2 d (map_one f) v)

theorem lower_f_three (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (h : #(({1,f wx,f wy} : Finset G)*forkThree (f wx) (f wy) v) = 12) :
    35 ≤ #(fiveGrid (f wx) (f wy)*forkThree (f wx) (f wy) v) +
      #(fiveGrid (f wy) (f wx)*forkThree (f wx) (f wy) v) := by
  rw [glue_f_three] at h ⊢
  exact (suffix_separated h block_counts.2.2.1).bulk h2 d fThreeLATest fThreeLBTest
    fThreeRATest fThreeRBTest rfl (fThreeCap.limit h2 d (map_one f) v)

theorem lower_f_four (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (h : #(({1,f wx,f wy} : Finset G)*forkFour (f wx) (f wy) v) = 12) :
    18 ≤ #(fiveGrid (f wx) (f wy)*forkFour (f wx) (f wy) v) ∨
      18 ≤ #(fiveGrid (f wy) (f wx)*forkFour (f wx) (f wy) v) := by
  rw [glue_f_four] at h ⊢
  have s := suffix_separated h block_counts.2.2.2
  by_contra! low
  obtain ⟨l,r⟩ := s.fork_low h2 d fFourLATest fFourLBTest fFourRATest fFourRBTest
    (Nat.le_of_lt_succ low.1) (Nat.le_of_lt_succ low.2)
  rw [hits_one] at l
  rw [hits_add,hits_one,hits_one] at r
  by_cases a : f joinRel0 = 1
  · have b := jointTest_sound h2 d joint01 a
    have c := jointTest_sound h2 d joint02 a
    have k := condition0Cap.limit h2 d a v
    rw [hits_add,hits_add] at k
    rw [ite_eq_left a] at l
    rw [ite_eq_right b,ite_eq_right c] at r
    omega
  rw [ite_eq_right a] at l
  by_cases b : f joinRel1 = 1
  · have c := jointTest_sound h2 d joint12 b
    have k := condition1Cap.limit h2 d b v
    rw [hits_add,hits_add] at k
    rw [ite_eq_left b,ite_eq_right c] at r
    omega
  rw [ite_eq_right b] at r
  by_cases c : f joinRel2 = 1
  · have k := condition2Cap.limit h2 d c v
    rw [hits_add,hits_add] at k
    rw [ite_eq_left c] at r
    omega
  rw [ite_eq_right c] at r
  have k := fFourCap.limit h2 d (map_one f) v
  rw [hits_add] at k
  omega

theorem lower_tones (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (h : #(({1,f wx,f wy} : Finset G)*forkThree (f wx) (f wy) v) = 12) :
    50 ≤ 2 * tones (f wx) (f wx) (f wy) v + tones (f wy) (f wx) (f wy) v := by
  rw [glue_f_three] at h
  have sep := suffix_separated h block_counts.2.2.1
  have l := sep.shades h2 d tintedLlightATest tintedLlightBTest tintedLdarkATest tintedLdarkBTest
  have r := sep.shades h2 d tintedRlightATest tintedRlightBTest tintedRdarkATest tintedRdarkBTest
  have k := tintedCap.limit h2 d (map_one f) v
  rw [hits_add,hits_add] at k
  omega

#print axioms lower_d_three
#print axioms lower_d_four
#print axioms lower_f_three
#print axioms lower_f_four
#print axioms lower_tones

end Kourovka.«20.12»
