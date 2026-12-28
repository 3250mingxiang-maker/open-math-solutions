/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Normalize

/-!
# Projection on short words

The normalized character lift has the same word counts as the original
directions up to any radius at which the height interval is shorter
than the period.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Moment
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {D : Finset G} {e : G → ℤ}

def axes (D : Finset G) (e : G → ℤ) : Finset (G × ℤ) := D.image (fun x => (x,e x))

theorem word_projection (D : Finset G) (e : G → ℤ) (r : ℕ) :
    (r • axes D e).image Prod.fst = r • D := by
  induction r with
  | zero => simp [singleton_zero]
  | succ r ih =>
    ext x
    rw [succ_nsmul,succ_nsmul,mem_image,mem_add]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨z,hz,t,ht,rfl⟩ := mem_add.mp hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact ⟨z.1,by rw [← ih]; exact mem_image_of_mem _ hz,y,hy,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      rw [← ih,mem_image] at ha
      obtain ⟨w,hw,rfl⟩ := ha
      refine ⟨w+(b,e b),add_mem_add hw ?_,rfl⟩
      exact mem_image.mpr ⟨b,hb,rfl⟩

theorem word_height {L : ℕ} (bound : ∀ x ∈ D, |e x| ≤ (L : ℤ)) (r : ℕ) {z : G × ℤ}
    (hz : z ∈ r • axes D e) :
    z ∈ pairs (D : Set G) e ∧ |z.2| ≤ (r : ℤ)*L := by
  induction r generalizing z with
  | zero =>
    have h : z = 0 := by simpa using hz
    subst z
    exact ⟨(pairs _ _).zero_mem,by simp⟩
  | succ r ih =>
    rw [succ_nsmul,mem_add] at hz
    obtain ⟨x,hx,b,hb,rfl⟩ := hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨hm,hh⟩ := ih hx
    refine ⟨(pairs _ _).add_mem hm (axis e hy),?_⟩
    change |x.2+e y| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add hh (bound _ hy)).trans_eq ?_)
    push_cast
    ring

theorem lift_word_count (M : Model (D : Set G) e)
    {L r : ℕ} (bound : ∀ x ∈ D, |e x| ≤ (L : ℤ)) (short : 2*r*L < M.q) :
    (r • axes D e).card = (r • D).card := by
  rw [← word_projection D e]
  symm
  apply card_image_of_injOn
  rintro ⟨x,j⟩ hj ⟨y,k⟩ hk h
  change x = y at h
  subst y
  obtain ⟨pm,pb⟩ := word_height bound r hj
  obtain ⟨qm,qb⟩ := word_height bound r hk
  change |j| ≤ _ at pb
  change |k| ≤ _ at qb
  have eq : (j : ZMod M.q) = (k : ZMod M.q) :=
    ((M.exactPairs x j).mp pm).symm.trans ((M.exactPairs x k).mp qm)
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub j k M.q).mp eq
  have hs : 2*((r : ℤ)*L) < M.q := by rw [← mul_assoc]; exact_mod_cast short
  have diff : |k-j| < (M.q : ℤ) := (abs_sub k j).trans_lt (by omega)
  have he : k-j = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg _)]
    exact diff)
  rw [sub_eq_zero.mp he]

#print axioms word_projection
#print axioms word_height
#print axioms lift_word_count

end Arxiv.«2612.03591».Lift
