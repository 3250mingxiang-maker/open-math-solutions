/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import relproof

/-!
# Kourovka 20.12. One conflict table for several weighted comparisons
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

structure DualBin where
  id : ℕ
  pair : ℕ
  point : ℕ
  avoid : List ℕ

def DualBin.use (b : DualBin) (pair : Bool) : Bin :=
  ⟨b.id,if pair then b.pair else b.point,b.avoid⟩

def conflicts (Z : List DualBin) := Z.flatMap (fun b => binPairs (b.use true))

def binView (Z : List DualBin) (pair : Bool) : List Bin :=
  (Z.map (fun b => b.use pair)).filter (0 < ·.weight)

theorem Rejects.view {Z : List DualBin} (h : Rejects q (conflicts Z)) (pair : Bool) :
    Rejects q ((binView Z pair).flatMap binPairs) := by
  intro s hs
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hb).1
  exact h s (List.mem_flatMap.mpr ⟨v,hv,mem⟩)

def capWords (w : ℕ → Alphabet) (Z : List DualBin) (pair : Bool) :=
  binWords w (binView Z pair)

theorem dual_limit {Z : List DualBin} {codes extra : List ℕ} {pair : Bool}
    (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy)) (g : G)
    (ok : verifyCaps w (conflicts Z) codes = true)
    (last : verifyCaps w (excesses [] n (binView Z pair)) extra = true) :
    hits f g (capWords w Z pair) ≤ n :=
  bin_limit (by simp [Together]) ((verifyCaps_sound h2 d ok).view pair) (verifyCaps_sound h2 d last)

#print axioms Rejects.view
#print axioms dual_limit

end Kourovka.«20.12»
