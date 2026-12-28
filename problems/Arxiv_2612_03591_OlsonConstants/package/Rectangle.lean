/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Strip

/-!
# Density and total weight in an oriented rectangle
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Coverage

variable {G : Type} [AddCommGroup G] {q : ℕ} {p : G →+ ZMod q}
  {A E : Finset G} {f : G → G × ℤ} {h L c a n : ℕ}

structure Rectangle (p : G →+ ZMod q) (A E : Finset G) (f : G → G × ℤ) (h L : ℕ) : Prop
    extends Strip p A E f h L where
  short : 10*L*h < 13*A.card
  large : 200 ≤ A.card
  dense : 819*A.card ≤ 1000*E.card

theorem positive_count (large : 200 ≤ c) (levels : 1 ≤ L) (short : 10*L*h < 13*c)
    (size : a+n = c) (cap : a*a ≤ 5*h) : 819*c ≤ 1000*n := by
  by_contra! lt
  have hi : 181*c ≤ 1000*a := by omega
  nlinarith [Nat.mul_le_mul_right h levels,Nat.mul_le_mul hi hi,
    Nat.mul_le_mul_right c large]

theorem make_rectangle [Fintype G] [DecidableEq G]
    (large : 200 ≤ A.card) (ha : IsZeroSumFree A) (onto : Function.Surjective p)
    (align : Oriented A p f) (levels : 1 ≤ L) (short : 10*L*Nat.card p.ker < 13*A.card)
    (hi : ∀ i ∈ A, (f i).2 ≤ (L : ℤ))
    (cap : KernelBounds (Nat.card p.ker) (zeros A f)) :
    Rectangle p A (exterior A f) f (Nat.card p.ker) L := by
  refine ⟨make_strip (by omega) ha onto align levels short hi cap,short,large,?_⟩
  exact positive_count large levels short
    (exterior_count (fun i mem => (align.2.1 i mem).1)) cap.2.1

theorem more_levels (box : Rectangle p A E f h L) (levels : 3 ≤ L) :
    895*A.card ≤ 1000*E.card := by
  by_contra! lt
  have hi : 105*A.card ≤ 1000*(A.card-E.card) := by omega
  nlinarith [box.short,box.missing,Nat.mul_le_mul_right h levels,Nat.mul_le_mul hi hi,
    Nat.mul_le_mul_right A.card box.large]

theorem five_levels (box : Rectangle p A E f h L) (levels : 5 ≤ L) :
    919*A.card ≤ 1000*E.card := by
  by_contra! lt
  have hi : 81*A.card ≤ 1000*(A.card-E.card) := by omega
  nlinarith [box.short,box.missing,Nat.mul_le_mul_right h levels,Nat.mul_le_mul hi hi,
    Nat.mul_le_mul_right A.card box.large]

theorem still_dense (box : Rectangle p A E f h L) (D : Finset G) (lo : 3 ≤ L)
    (few : L ≤ 10) (size : E.card ≤ D.card+(L-4)+4) : 2*(L*h) < 3*D.card := by
  have := box.large
  have hu := box.short
  rw [mul_assoc] at hu
  by_cases hv : 5 ≤ L
  · have := five_levels box hv
    omega
  have := more_levels box lo
  omega

theorem many_rows (box : Rectangle p A E f h L) (few : L ≤ 10) : 16 < h := by
  nlinarith [box.large,box.count,box.dense,Nat.mul_le_mul_right h few]

theorem medium_rows (box : Rectangle p A E f h L) (lo : 3 ≤ L) (few : L ≤ 10) :
    18 ≤ h := by
  nlinarith [box.large,box.count,more_levels box lo,Nat.mul_le_mul_right h few]

theorem long_side (box : Rectangle p A E f h L) (lo : 3 ≤ L) (few : L ≤ 10)
    (high : 720 ≤ A.card) : 64 ≤ h := by
  nlinarith [box.count,more_levels box lo,Nat.mul_le_mul_right h few]

#print axioms five_levels
#print axioms medium_rows
#print axioms positive_count
#print axioms make_rectangle
#print axioms still_dense
#print axioms many_rows
#print axioms more_levels
#print axioms long_side

end Arxiv.«2612.03591».Threshold
