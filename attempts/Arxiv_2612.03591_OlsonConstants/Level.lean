/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Extend
public import Height

/-!
# A full row in a prime kernel

Translate a selection within the row by an element of the kernel.
For any strict internal count the induced translation on the sum
takes every value in the kernel. The row need not be a subgroup.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Coverage

open Finset Support

variable {G ι : Type*} [AddCommGroup G] {A B : Finset ι}

theorem shift_selection {f : ι → G} {u : G} (inj : Set.InjOn f A)
    (moves : ∀ i ∈ A, ∃ j ∈ A, f j = f i+u) (sub : B ⊆ A) :
    ∃ C ⊆ A, ∑ j ∈ C, f j = (∑ i ∈ B, f i)+B.card • u := by
  classical
  rcases A.eq_empty_or_nonempty with h|⟨a,ha⟩
  · have hb : B = ∅ := Subset.antisymm (h ▸ sub) (empty_subset _)
    exact ⟨∅,empty_subset _,by simp [hb]⟩
  let _ : Nonempty ι := ⟨a⟩
  choose! g hg he using moves
  have hi : Set.InjOn g B := by
    intro i hi j hj e
    apply inj (sub hi) (sub hj)
    exact add_right_cancel (((he i (sub hi)).symm.trans (congrArg f e)).trans (he j (sub hj)))
  refine ⟨B.image g,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hg i (sub hi)
  · rw [sum_image hi, sum_congr rfl (fun i hi => he i (sub hi)),sum_add_distrib,sum_const]

variable [Finite G] {q : ℕ} {p : G →+ ZMod q} {f : ι → G × ℤ}

theorem kernel_move {j : ℕ} (cp : j.Coprime (Nat.card p.ker)) {x : G} (hx : p x = 0) :
    ∃ y : G, p y = 0 ∧ j • y = x := by
  let d : p.ker → p.ker := fun a => j • a
  have inj : Function.Injective d := by
    intro u v e
    have hz : j • (u-v) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr e
    have t := Nat.eq_one_of_dvd_coprimes cp (addOrderOf_dvd_of_nsmul_eq_zero hz)
      (addOrderOf_dvd_natCard (u-v))
    have he : (1:ℕ) • (u-v) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq t)
    simpa only [one_smul,sub_eq_zero] using he
  obtain ⟨y,hy⟩ := ((Nat.bijective_iff_injective_and_card d).mpr ⟨inj,rfl⟩).2 ⟨x,hx⟩
  exact ⟨y,y.property,congrArg Subtype.val hy⟩

theorem full_level (hp : Compatible p A f) (hu : ∀ i ∈ A, (f i).2 = 1)
    (inj : Set.InjOn (fun i => (f i).1) A) (size : A.card = Nat.card p.ker)
    (y : G) (hy : p y = 0) (i : ι) (hi : i ∈ A) :
    ∃ j ∈ A, f j = f i+(y,0) := by
  classical
  let _ := Fintype.ofFinite G
  have h (j : ι) (hj : j ∈ A) : p (f j).1 = 1 := by rw [hp j hj,hu j hj,Int.cast_one]
  have eq : A.image (fun k => (f k).1) = univ.filter (fun x : G => p x = 1) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,h k hk⟩
    · rw [card_image_of_injOn inj,size,Nat.card_eq_fintype_card]
      exact fibre_le_kernel _ _ _
  have hv : (f i).1+y ∈ A.image (fun k => (f k).1) := by
    rw [eq]
    exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,hy,h i hi,add_zero]⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp hv
  exact ⟨j,hj,Prod.ext he (by simp [hu j hj,hu i hi])⟩

variable [DecidableEq G]

theorem level_term (hp : Compatible p A f) (hu : ∀ i ∈ A, (f i).2 = 1)
    (inj : Set.InjOn (fun i => (f i).1) A) (size : A.card = Nat.card p.ker)
    {j : ℕ} (le : j ≤ A.card) (cp : j.Coprime (Nat.card p.ker))
    (x : G) (hx : p x = (j : ZMod q)) : 1 ≤ (reps A f (x,(j:ℤ))).card := by
  obtain ⟨T,ht,hj⟩ := exists_subset_card_eq le
  let S := ∑ i ∈ T, f i
  have hs : S.2 = j := by
    change AddMonoidHom.snd G ℤ (∑ i ∈ T, f i) = _
    rw [map_sum,sum_congr rfl (show ∀ i ∈ T, AddMonoidHom.snd G ℤ (f i) = 1 from
          fun i hi => hu i (ht hi)),sum_const,hj]
    simp
  have hp' : p S.1 = (j : ZMod q) := by
    have hc : Compatible p T f := fun i hi => hp i (ht hi)
    rw [compatible_sum hc,hs,Int.cast_natCast]
  obtain ⟨y,hy,he⟩ := kernel_move (p := p) cp (x := x-S.1) (by rw [map_sub,hp',hx,sub_self])
  have hf : Set.InjOn f A := fun _ hi _ hj eq => inj hi hj (congrArg Prod.fst eq)
  obtain ⟨C,hc,hm⟩ := shift_selection hf (full_level hp hu inj size y hy) ht
  refine card_pos.mpr ⟨C,mem_reps.mpr ⟨hc,?_⟩⟩
  rw [hm,hj,Prod.smul_mk,he,smul_zero]
  exact Prod.ext (show S.1+(x-S.1) = x by abel) (show S.2+0 = j by omega)

theorem prime_level (hp : Compatible p A f) (hu : ∀ i ∈ A, (f i).2 = 1)
    (inj : Set.InjOn (fun i => (f i).1) A) (size : A.card = Nat.card p.ker)
    (prime : A.card.Prime) :
    Fills p A f 1 ((A.card:ℤ)-1) := by
  intro j hl hh x hx
  have cp : j.toNat.Coprime A.card :=
    (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have h := level_term hp hu inj size (j := j.toNat) (by omega) (size ▸ cp)
    x (by rw [hx,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)])
  rwa [Int.toNat_of_nonneg (by omega)] at h

#print axioms shift_selection
#print axioms kernel_move
#print axioms full_level
#print axioms level_term
#print axioms prime_level

end Arxiv.«2612.03591».Coverage
