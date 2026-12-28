/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import QuotientFive

/-!
# Two centered tables for a quotient of order seven
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

variable {a b c d i j k p r s t : ℕ}

theorem three_centers : ∀ b c d : Fin 3,
    0 < b.val → 0 < c.val → 0 < d.val →
    ∀ z : Fin 7, ∀ i j k : Fin 3,
      ∃ r s t : Fin 3, r.val ≤ b.val ∧ s.val ≤ c.val ∧ t.val ≤ d.val ∧
        (r.val + 2*s.val + 3*t.val)%7 = z.val ∧
        b.val*b.val+c.val*c.val+d.val*d.val ≤
          4*(r.val*(b.val-r.val)+s.val*(c.val-s.val)+t.val*(d.val-t.val)) +
            (if r=i ∧ s=j ∧ t=k then 5 else 9) := by
  decide +kernel

theorem two_centers : ∀ b c d : Fin 4,
    ((b.val = 0 ∧ 2 ≤ c.val ∧ 2 ≤ d.val) ∨
     (c.val = 0 ∧ 2 ≤ d.val ∧ 2 ≤ b.val) ∨
     (d.val = 0 ∧ 2 ≤ b.val ∧ 2 ≤ c.val)) →
    ∀ z : Fin 7, ∃ r s t : Fin 4, r.val ≤ b.val ∧ s.val ≤ c.val ∧ t.val ≤ d.val ∧
      (r.val + 2*s.val + 3*t.val)%7 = z.val ∧
      b.val*b.val+c.val*c.val+d.val*d.val ≤
        4*(r.val*(b.val-r.val)+s.val*(c.val-s.val)+t.val*(d.val-t.val)) + 13 := by
  decide +kernel

#print axioms three_centers
#print axioms two_centers

end Arxiv.«2612.03591».Fibres
