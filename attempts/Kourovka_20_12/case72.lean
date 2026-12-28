/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_lift
public import horn72_seeds
public import horn72_stops
public import horn72_algebra
public import horn72_p0
public import horn72_p1
public import horn72_p2
public import horn72_p3
public import horn72_p4
public import horn72_p5
public import horn72_p6
public import horn72_p7
public import horn72_p8
public import horn72_p9
public import horn72_p10
public import horn72_p11
public import horn72_p12
public import horn72_p13
public import horn72_p14
public import horn72_p15
public import horn72_p16
public import horn72_p17
public import horn72_p18
public import horn72_p19
public import horn72_p20

/-!
# Kourovka 20.12. Remaining condition for the parallel case 72
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- The remaining 28,210 steps, beginning at row 596382 (zero based). -/
def Finish72 : Prop :=
  ∀ P : ℕ → Prop, ForbidRange (OffLit P) horn72DB 0 596382 → False

theorem horn72Prefix {P : ℕ → Prop} (h0 : ForbidRange (OffLit P) horn72DB 0 383058) :
    ForbidRange (OffLit P) horn72DB 0 596382 := by
  have h1 := horn72P0Extend h0
  have h2 := horn72P1Extend h1
  have h3 := horn72P2Extend h2
  have h4 := horn72P3Extend h3
  have h5 := horn72P4Extend h4
  have h6 := horn72P5Extend h5
  have h7 := horn72P6Extend h6
  have h8 := horn72P7Extend h7
  have h9 := horn72P8Extend h8
  have h10 := horn72P9Extend h9
  have h11 := horn72P10Extend h10
  have h12 := horn72P11Extend h11
  have h13 := horn72P12Extend h12
  have h14 := horn72P13Extend h13
  have h15 := horn72P14Extend h14
  have h16 := horn72P15Extend h15
  have h17 := horn72P16Extend h16
  have h18 := horn72P17Extend h17
  have h19 := horn72P18Extend h18
  have h20 := horn72P19Extend h19
  have h21 := horn72P20Extend h20
  exact h21

theorem no_72_of_finish (finish : Finish72) (h2 : HasUniqueNProd 2 G) (x y u v w : G) :
    ¬ MarkedWords x y x 1 x u v w := by
  intro g
  obtain ⟨_,d⟩ := encode72 h2 g
  have initial := horn72Seeds d
  have excluded := horn72Valid d.data
  have input := horn72Algebra h2 excluded initial
  exact finish _ (horn72Prefix input)

#print axioms horn72Prefix
#print axioms no_72_of_finish

end Kourovka.«20.12»
