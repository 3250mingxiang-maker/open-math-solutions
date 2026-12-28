/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import AxesGroup
public import Directions

/-!
# Fixing the signs and attaining the largest height
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset Support Moment Growth

variable {G : Type} [AddCommGroup G] {D : Finset G} {e : G → ℤ} {q : ℕ}

theorem congruent_short {x y : ℤ} (eq : (x : ZMod q) = (y : ZMod q))
    (small : 2 * |x| < q) (bound : 2 * |y| ≤ q) : x = y := by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y q).mp eq
  have diff : |y-x| < q := (abs_sub y x).trans_lt (by omega)
  have he : y-x = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg _)]
    exact diff)
  exact (sub_eq_zero.mp he).symm

theorem axes_signed (M : Model (D : Set G) e) (small : ∀ x ∈ D, 2 * |e x| < M.q)
    (x : G) (hx : x ∈ D) : e x = signedPhase M.p x := by
  let : NeZero M.q := ⟨M.pos.ne'⟩
  refine congruent_short ((axis_cast M hx).symm.trans (signed_cast M.p x).symm) (small x hx) ?_
  unfold signedPhase
  rw [← Int.natCast_natAbs]
  have := ZMod.natAbs_valMinAbs_le (M.p x)
  omega

theorem axes_signs (M : Model (D : Set G) e) (hz : 0 ∈ D) (sym : ∀ x ∈ D, -x ∈ D)
    (small : ∀ x ∈ D, 2 * |e x| < M.q) :
    e 0 = 0 ∧ ∀ x ∈ D, e (-x) = -e x := by
  constructor
  · apply congruent_short (q := M.q) _ (small 0 hz)
    · simp
    · rw [← axis_cast M hz,map_zero,Int.cast_zero]
  · intro x hx
    exact congruent_short (q := M.q) (by
      rw [← axis_cast M (sym x hx),map_neg,Int.cast_neg,← axis_cast M hx])
      (small _ (sym x hx)) (by rw [abs_neg]; exact (small x hx).le)

theorem nonzero_axis (M : Model (D : Set G) e) : ∃ x ∈ D, e x ≠ 0 := by
  by_contra! all
  have vanish : pairs (D : Set G) e ≤ (AddMonoidHom.snd G ℤ).ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact all x hx
  obtain ⟨x,hx⟩ := heights_onto M 1
  have he : altitude (D : Set G) e x = 0 := vanish x.property
  omega

theorem high_axis (M : Model (D : Set G) e) (sym : ∀ x ∈ D, -x ∈ D)
    (sign : ∀ x ∈ D, e (-x) = -e x) :
    ∃ L : ℕ, 0 < L ∧ (∀ x ∈ D, |e x| ≤ L) ∧ ∃ g ∈ D, e g = L := by
  obtain ⟨x,hx,hne⟩ := nonzero_axis M
  obtain ⟨g,hg,high⟩ := exists_max_image D e ⟨x,hx⟩
  have abs_bound (z : G) (hz : z ∈ D) : |e z| ≤ e g := by
    have hlo := high _ (sym z hz)
    rw [sign z hz] at hlo
    exact abs_le.mpr ⟨by omega,high z hz⟩
  have pos := (abs_pos.mpr hne).trans_le (abs_bound x hx)
  exact ⟨(e g).toNat,by omega,fun z hz => (abs_bound z hz).trans (by omega),g,hg,by omega⟩

#print axioms congruent_short
#print axioms axes_signed
#print axioms axes_signs
#print axioms nonzero_axis
#print axioms high_axis

end Arxiv.«2612.03591».Lift
