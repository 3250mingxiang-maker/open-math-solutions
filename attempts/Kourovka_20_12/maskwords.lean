/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import maskpages
public import relproof

/-!
# Kourovka 20.12. Verifying forbidden contacts by short group relations
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G} {V : ℕ → G}
variable {w : ℕ → Alphabet} {t : ℕ → ℕ} {k m n : ℕ}

/-- Tag 3 is reserved for an equation in the two generators alone. -/
def Contact (f : Alphabet →* G) (V : ℕ → G) (w : ℕ → Alphabet) (t : ℕ → ℕ) (i : ℕ) :=
  f (w i) = if t i = 3 then 1 else V (t i)

/-- Take a positive root only after checking the power equality. -/
def checkedRoot (u : Alphabet) (n : ℕ) : Alphabet :=
  if n = 0 then u else
    let r := FreeGroup.mk (u.toWord.take (u.toWord.length / (n+1)))
    if r^(n+1) = u then r else 1

theorem checkedRoot_eval {u : Alphabet} (h2 : HasUniqueNProd 2 G) (hu : f u = 1) (n : ℕ) :
    f (checkedRoot u n) = 1 := by
  classical
  unfold checkedRoot
  split
  · exact hu
  dsimp only
  split
  · rename_i e
    rw [← e,map_pow] at hu
    by_contra ne
    exact positive_power_ne h2 ne (Nat.zero_lt_succ n) hu
  exact map_one _

def termNeed (k : ℕ) : ℕ := 2^(k%256) ||| 2^(k/256%256)

def termRel (w : ℕ → Alphabet) (t : ℕ → ℕ) (k : ℕ) : Alphabet :=
  let i := k%256
  let j := k/256%256
  let a := if t i = 3 then w i else if t i = t j then w i*(w j)⁻¹ else 1
  checkedRoot (turnRel a (k/65536%32)) (k/2097152%16)

theorem termRel_eval (h2 : HasUniqueNProd 2 G)
    (ok : AllOn (Contact f V w t) (termNeed k)) : f (termRel w t k) = 1 := by
  have x := AllOn.unit_iff.mp ok.left
  have y := AllOn.unit_iff.mp ok.right
  unfold Contact at x y
  unfold termRel
  dsimp only
  apply checkedRoot_eval h2
  rw [turnRel_eval]
  split
  · rename_i a
    exact x.trans (ite_eq_left a)
  split
  · rename_i e
    rw [map_mul,map_inv,x,y,e,mul_inv_cancel]
  exact map_one _

/-- Bits 0 through 24 and 25 through 49 specify two equalities and
their rotations. The high field tests their product against (81). -/
def termTest (w : ℕ → Alphabet) (t : ℕ → ℕ) (m k : ℕ) : Bool :=
  let h := k/33554432
  let b := h/33554432
  withinMask (termNeed k ||| termNeed h) m &&
    decide (turnRel (termRel w t k * termRel w t h) (b%128) =
      testShift (banned (b/8192%1048576)) (b/128%64))

theorem termTest_imp (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy))
    (h : termTest w t m k = true) : MaskBan (Contact f V w t) m := by
  intro hm
  simp only [termTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have p := hm.submask h.1
  have v := termRel_eval h2 p.left
  have z := termRel_eval h2 p.right
  have e := (turnRel_eval (f := f) (termRel w t k * termRel w t (k/33554432))
    (k/33554432/33554432%128)).mpr (by rw [map_mul,v,z,mul_one])
  rw [h.2,testShift_eval] at e
  exact banned_ne h2 dir _ e

theorem termTest_segment {M source : ℕ → ℕ} (h2 : HasUniqueNProd 2 G)
    (dir : Directions (f wx) (f wy))
    (h : segment (fun i => termTest w t (M i) (source i)) 0 n = true) :
    ForbidRange (Contact f V w t) M 0 n :=
  by
    intro j lo hi
    have chk := segment_at h lo hi
    exact termTest_imp h2 dir chk

#print axioms checkedRoot_eval
#print axioms termRel_eval
#print axioms termTest_imp
#print axioms termTest_segment

end Kourovka.«20.12»
