/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Occupied
public import Pairs

/-!
# Sum of complete exterior rows

Pair each term of a full row with its reflection about a chosen
lift of the row height. This negates the total displacement in the
kernel. In odd kernel order the displacement therefore vanishes.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Packing

open Finset

variable {G ι : Type*} [AddCommGroup G] [Finite G] {q : ℕ} {p : G →+ ZMod q}
  {w : ι → ℕ} {g : ι → G} {A : Finset ι} {s : ℕ}

theorem full_sum (inj : Set.InjOn g A) (hp : ∀ i ∈ A, p (g i) = (w i : ZMod q))
    (positive : ∀ i ∈ A, 0 < w i) (num : A.card = Nat.card p.ker*s)
    (total : 2*∑ i ∈ A, w i = Nat.card p.ker*s*(s+1))
    (odd : Odd (Nat.card p.ker)) {v : G} (hv : p v = 1) :
    ∑ i ∈ A, g i = (∑ i ∈ A, w i) • v := by
  let d : ι → G := fun i => g i - w i • v
  have flip (i : ι) (hi : i ∈ A) : ∃ j ∈ A, w j = w i ∧ g j = w i • v - d i := by
    apply complete_fibre inj hp positive num total i hi
    simp [d,map_sub,map_nsmul,hv,hp i hi]
  choose r mem rwgt rg using flip
  have neg (i : ι) (hi : i ∈ A) : d (r i hi) = -d i := by
    change g (r i hi)-w (r i hi) • v = -d i
    rw [rwgt i hi,rg i hi]
    abel
  have twice (i : ι) (hi : i ∈ A) : r (r i hi) (mem i hi) = i := by
    apply inj (mem _ _) hi
    rw [rg,rwgt,neg]
    unfold d
    abel
  have e : (∑ i ∈ A, d i) = ∑ i ∈ A, -d i := by
    apply sum_bij' r r mem mem twice twice
    intro i hi
    rw [neg,neg_neg]
  rw [sum_neg_distrib] at e
  let u := ∑ i ∈ A, d i
  have h₂ : (2:ℕ) • u = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
  have hu : u ∈ p.ker := by
    apply AddMonoidHom.mem_ker.mpr
    unfold u
    rw [map_sum]
    apply sum_eq_zero
    intro i hi
    simp [d,map_sub,map_nsmul,hv,hp i hi]
  have h₃ : Nat.card p.ker • u = 0 := by
    have h : Nat.card p.ker • (⟨u,hu⟩ : p.ker) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
    exact congrArg Subtype.val h
  have ho := Nat.eq_one_of_dvd_coprimes odd.coprime_two_left
    (addOrderOf_dvd_of_nsmul_eq_zero h₂) (addOrderOf_dvd_of_nsmul_eq_zero h₃)
  have hz : (1:ℕ) • u = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
  rw [one_smul] at hz
  unfold u d at hz
  rwa [sum_sub_distrib,sub_eq_zero,← sum_smul] at hz

theorem cyclic_of_lift [NeZero q] (onto : Function.Surjective p)
    (prime : (Nat.card p.ker).Prime) {v : G} (hv : p v = 1) (nz : q • v ≠ 0) :
    IsAddCyclic G := by
  let _ := Fintype.ofFinite G
  have dv : q ∣ addOrderOf v := by
    have hz : addOrderOf v • (1 : ZMod q) = 0 := by
      rw [← hv,← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
    have := addOrderOf_dvd_of_nsmul_eq_zero hz
    rwa [ZMod.addOrderOf_one] at this
  have size : Nat.card G = q*Nat.card p.ker := by
    rw [Nat.card_eq_fintype_card,Lift.quotient_size p onto,mul_comm]
  apply isAddCyclic_of_addOrderOf_eq_card v
  have h := addOrderOf_dvd_natCard v
  obtain ⟨r,hr⟩ := dv
  rw [hr,size] at h ⊢
  have hh := (Nat.dvd_prime prime).mp (Nat.dvd_of_mul_dvd_mul_left (NeZero.pos q) h)
  rcases hh with rfl | rfl
  · rw [mul_one] at hr
    exact (nz (hr ▸ addOrderOf_nsmul_eq_zero v)).elim
  · rfl

#print axioms full_sum
#print axioms cyclic_of_lift

end Arxiv.«2612.03591».Packing
