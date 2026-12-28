/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import mask_options

/-!
# Kourovka 20.12. Tests for a triangle of contact ratios
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i j : ℕ} {u v : G}

/-- The first two targets are given. The third is their ordered quotient. -/
def triTarget (u v : G) (j : ℕ) := if j = 0 then u else if j = 1 then v else v*u⁻¹

def triNeed (k : ℕ) := 2^(k%128) ||| 2^(k/128%128) ||| 2^(k/16384%128)

def triBase (w : ℕ → Alphabet) (t : ℕ → ℕ) (k : ℕ) :=
  let a := k%128
  let b := k/128%128
  let c := k/16384%128
  if t a = 0 ∧ t b = 1 ∧ t c = 2 then w b * (w a)⁻¹ * (w c)⁻¹ else 1

theorem triBase_eval (ok : AllOn (Contact f (triTarget u v) w t) (triNeed k)) :
    f (triBase w t k) = 1 := by
  have a := AllOn.unit_iff.mp ok.left.left
  have b := AllOn.unit_iff.mp ok.left.right
  have c := AllOn.unit_iff.mp ok.right
  unfold triBase
  dsimp only
  split
  · rename_i h
    simp [Contact,triTarget,h.1,h.2.1,h.2.2] at a b c
    rw [map_mul,map_mul,map_inv,map_inv,b,a,c,mul_inv_cancel]
  exact map_one _

def triRel (w : ℕ → Alphabet) (t : ℕ → ℕ) (k : ℕ) :=
  checkedRoot (turnRel (triBase w t k) (k/2097152%64)) (k/134217728%16)

theorem triRel_eval (h2 : HasUniqueNProd 2 G)
    (ok : AllOn (Contact f (triTarget u v) w t) (triNeed k)) :
    f (triRel w t k) = 1 := by
  apply checkedRoot_eval h2
  exact (turnRel_eval _ _).mpr (triBase_eval ok)

/-- Combine a triangle relation with a difference of contacts of the same type. -/
def triTest (w : ℕ → Alphabet) (t : ℕ → ℕ) (m k : ℕ) : Bool :=
  let h := k/2147483648
  let b := h/33554432
  withinMask (triNeed k ||| termNeed h) m &&
    decide (turnRel (triRel w t k * termRel w t h) (b%128) =
      testShift (banned (b/8192%1048576)) (b/128%64))

theorem triTest_imp (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy))
    (h : triTest w t m k = true) : MaskBan (Contact f (triTarget u v) w t) m := by
  intro hm
  simp only [triTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have p := hm.submask h.1
  have a := triRel_eval h2 p.left
  have b := termRel_eval h2 p.right
  have e := (turnRel_eval (f := f) (triRel w t k * termRel w t (k/2147483648))
    (k/2147483648/33554432%128)).mpr (by rw [map_mul,a,b,mul_one])
  rw [h.2,testShift_eval] at e
  exact banned_ne h2 dir _ e

theorem triTest_segment {M source : ℕ → ℕ} (h2 : HasUniqueNProd 2 G)
    (dir : Directions (f wx) (f wy))
    (h : segment (fun j => triTest w t (M j) (source j)) i n = true) :
    ForbidRange (Contact f (triTarget u v) w t) M i n := by
  intro j lo hi
  have ok := segment_at h lo hi
  exact triTest_imp h2 dir ok

#print axioms triBase_eval
#print axioms triRel_eval
#print axioms triTest_imp
#print axioms triTest_segment

end Kourovka.«20.12»
