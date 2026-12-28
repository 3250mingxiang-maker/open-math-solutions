/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Window

/-!
# Common geometric data needed for the Fourier tests
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth

open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {C Z : Finset G} {m : ℕ}

structure Shape (C Z : Finset G) : Prop where
  positive : 0 < C.card
  nonempty : Z.Nonempty
  side : 2*Z.card ≤ Fintype.card G
  gen : AddSubgroup.closure (C : Set G) = ⊤
  wide : 19*C.card ≤ 10*(directions C).card
  balls : ∀ j : ℕ, min (5*Fintype.card G) (7*C.card*(j+1)) ≤
    5*((j+1) • directions C).card

theorem window_shape (data : Window m C Z) : Shape C Z := by
  have large := data.large
  have lower := data.lower
  have thick := data.thick
  exact ⟨by omega,card_pos.mp (by nlinarith), data.side,data.gen,data.wide,data.balls⟩

#print axioms window_shape

end Arxiv.«2612.03591».Threshold
