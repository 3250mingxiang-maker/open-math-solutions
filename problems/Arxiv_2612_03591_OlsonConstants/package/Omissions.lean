/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Capacity

/-!
# Cost of missing slots

At a reference height R, every unused slot at height t < R costs R-t
relative to the cheapest packing. The excess also pays for each term
above R. We keep these two costs together.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Packing

open Finset

variable {ι : Type*} {A : Finset ι} {w : ι → ℕ} {R M h z J P : ℕ}

/-- Number of terms at heights at most t. -/
def low (A : Finset ι) (w : ι → ℕ) (t : ℕ) : ℕ :=
  (A.filter (fun i => w i ≤ t)).card

def extra (A : Finset ι) (w : ι → ℕ) (R : ℕ) : ℕ :=
  ∑ i ∈ A, (w i-R)

theorem step (A : Finset ι) (w : ι → ℕ) (t : ℕ) :
    low A w (t+1) = low A w t + (A.filter fun i => w i = t+1).card := by
  classical
  have he : A.filter (fun i => w i ≤ t+1) =
      (A.filter fun i => w i ≤ t) ∪ (A.filter fun i => w i = t+1) := by
    ext i
    by_cases hi : i ∈ A
    · simp only [mem_filter,mem_union,hi,true_and]
      omega
    · simp [hi]
  have hd : Disjoint (A.filter fun i => w i ≤ t) (A.filter fun i => w i = t+1) := by
    apply disjoint_left.mpr
    intro i hi hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  unfold low
  rw [he,card_union_of_disjoint hd]

theorem slot_deficit (cap : ∀ j, (A.filter fun i => w i = j).card ≤ h)
    (missing : low A w M+z ≤ M*h) (t : ℕ) (ht : M ≤ t) :
    low A w t+z ≤ t*h := by
  induction t, ht using Nat.le_induction with
  | base => exact missing
  | succ n hn ih =>
    rw [step,Nat.succ_mul]
    have := cap (n+1)
    omega

theorem layers (d R : ℕ) : (∑ t ∈ range R, if d ≤ t then 1 else 0 : ℕ) = R-d := by
  have eq : (range R).filter (fun j => d ≤ j) = Ico d R := by
    ext j
    simp [and_comm]
  rw [← sum_filter,eq,sum_const,Nat.card_Ico,smul_eq_mul,mul_one]

theorem split (A : Finset ι) (w : ι → ℕ) (R : ℕ) :
    A.card*R + extra A w R =
      (∑ i ∈ A, w i) + ∑ t ∈ range R, low A w t := by
  have eq (t : ℕ) : low A w t = ∑ i ∈ A, if w i ≤ t then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  have hr : A.card*R = ∑ _i ∈ A, R := by simp
  simp_rw [eq]
  rw [hr,extra,sum_comm (s := range R) (t := A),← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [layers]
  omega

theorem layer_bound (positive : ∀ i ∈ A, 0 < w i)
    (cap : ∀ j, (A.filter fun i => w i = j).card ≤ h)
    (missing : low A w M+z ≤ M*h) (R : ℕ) :
    (∑ t ∈ range R, low A w t) + (R-M)*z ≤ (∑ t ∈ range R, t)*h := by
  have none : low A w 0 = 0 := by
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun i hi => (positive i hi).not_ge
  have bound (t : ℕ) (_ht : t ∈ range R) :
      low A w t + (if M ≤ t then 1 else 0)*z ≤ t*h := by
    split_ifs with ht
    · rw [one_mul]
      exact slot_deficit cap missing t ht
    · rw [zero_mul]
      exact slot_deficit cap (M := 0) (by simp [none]) t (Nat.zero_le t)
  have hs := sum_le_sum bound
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, layers] at hs
  exact hs

theorem loss (positive : ∀ i ∈ A, 0 < w i)
    (cap : ∀ j, (A.filter fun i => w i = j).card ≤ h)
    (missing : low A w M+z ≤ M*h)
    (packed : P + (∑ t ∈ range R, t)*h = A.card*R) :
    P + (R-M)*z + extra A w R ≤ ∑ i ∈ A, w i := by
  have := split A w R
  have := layer_bound positive cap missing R
  omega

theorem packing_identity (r : ℕ) (num : A.card = (R-1)*h+r)
    (hp : 2*P = (R-1)*R*h+2*R*r) :
    P + (∑ t ∈ range R, t)*h = A.card*R := by
  have hi := sum_range_id_mul_two R
  rw [num]
  nlinarith [congrArg (fun t => t*h) hi]

theorem omissions (positive : ∀ i ∈ A, 0 < w i)
    (cap : ∀ j, (A.filter fun i => w i = j).card ≤ h)
    (packed : P + (∑ t ∈ range R, t)*h = A.card*R)
    (cost : ∑ i ∈ A, w i ≤ P+J) (hm : M < R) :
    M*h ≤ low A w M + J/(R-M) := by
  have hl := loss positive cap (M := M) (z := M*h-low A w M)
    (by
      have hz : low A w 0 = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi => (positive i hi).not_ge)
      have he := slot_deficit cap (M := 0) (z := 0) (by simp [hz]) M (Nat.zero_le M)
      omega) packed
  have he : M*h-low A w M ≤ J/(R-M) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    omega
  omega

theorem height_bound (positive : ∀ i ∈ A, 0 < w i)
    (cap : ∀ j, (A.filter fun i => w i = j).card ≤ h)
    (packed : P + (∑ t ∈ range R, t)*h = A.card*R)
    (cost : ∑ i ∈ A, w i ≤ P+J) {i : ι} (hi : i ∈ A) :
    w i ≤ R+J := by
  have hz : low A w 0 = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi => (positive i hi).not_ge)
  have hl := loss positive cap (M := 0) (z := 0) (by simp [hz]) packed
  have he : w i-R ≤ extra A w R :=
    single_le_sum (f := fun j => w j-R) (fun _ _ => Nat.zero_le _) hi
  omega

#print axioms step
#print axioms slot_deficit
#print axioms layers
#print axioms split
#print axioms layer_bound
#print axioms loss
#print axioms packing_identity
#print axioms omissions
#print axioms height_bound

end Arxiv.«2612.03591».Packing
