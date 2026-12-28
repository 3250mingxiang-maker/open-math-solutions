/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn72_p21
public import horn72_p22
public import horn72_p23
public import horn72_p24

/-!
# Kourovka 20.12. The last 28,210 propagation lines in case 72

This module needs only the clause database and its four final proof pages.
The proposition below is the expansion of Finish72 in case72.lean.
-/
@[expose] public section
namespace Kourovka.«20.12»

theorem horn72Finish : ∀ P : ℕ → Prop, ForbidRange (OffLit P) horn72DB 0 596382 → False := by
  intro P h
  have h1 := horn72P21Extend h
  have h2 := horn72P22Extend h1
  have h3 := horn72P23Extend h2
  have h4 := horn72P24Extend h3
  exact rup_end h4 (by decide) horn72Last

#print axioms horn72Finish

end Kourovka.«20.12»
