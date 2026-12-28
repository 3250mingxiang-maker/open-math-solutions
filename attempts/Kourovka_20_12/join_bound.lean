/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import block_forms

/-!
# Kourovka 20.12. Combining the local and cross terms in the two-block count
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {x y u v w : G} {C : Finset G} {A B P Q X Y : Finset Alphabet}
variable {M N : Multiset Alphabet} {m n : ℕ} {S T : List Alphabet} {s t : List ℕ}

variable {S' T' : List Alphabet} {s' t' : List ℕ} {z : Alphabet}

theorem suffixApart.bulk (sep : suffixApart f v P Q) (h2 : HasUniqueNProd 2 G)
    (d : Directions (f wx) (f wy))
    (a : LossCheck (wL*P) m 0 S s) (b : LossCheck (wL*Q) n 0 T t)
    (c : LossCheck (wR*P) m 0 S' s') (e : LossCheck (wR*Q) n 0 T' t')
    (sum : m+n = 19) (cap : hits f v (joinWords P Q wL + joinWords P Q wR) ≤ 3) :
    35 ≤ #(fiveGrid (f wx) (f wy) * glue f v P Q) +
      #(fiveGrid (f wy) (f wx) * glue f v P Q) := by
  have l := sep.loss h2 d a b
  have r := sep.loss h2 d c e
  rw [no_internal] at l r
  rw [hits_add] at cap
  unfold joinWords at cap
  rw [glue_five,glue_five]
  simp only [wL,wR] at l r cap
  omega

theorem suffixApart.shades (sep : suffixApart f v fThree smallPair) (h2 : HasUniqueNProd 2 G)
    (d : Directions (f wx) (f wy))
    (a : LossCheck (lightA z) 5 0 S s) (b : LossCheck (lightB z) 4 0 T t)
    (c : LossCheck (darkA z) 6 0 S' s') (e : LossCheck (darkB z) 3 0 T' t') :
    18 ≤ tones (f z) (f wx) (f wy) v + hits f v (tintedWords z) := by
  have i := sep.loss h2 d a b
  have j := sep.loss h2 d c e
  rw [no_internal] at i j
  rw [tones_glue,tintedWords,hits_add]
  omega

theorem suffixApart.fork_low (sep : suffixApart f v fFour smallPoint) (h2 : HasUniqueNProd 2 G)
    (d : Directions (f wx) (f wy))
    (a : LossCheck (wL*fFour) 14 M S s) (b : LossCheck (wL*smallPoint) 5 0 T t)
    (c : LossCheck (wR*fFour) 14 N S' s') (e : LossCheck (wR*smallPoint) 5 0 T' t')
    (left : #(fiveGrid (f wx) (f wy) * glue f v fFour smallPoint) ≤ 17)
    (right : #(fiveGrid (f wy) (f wx) * glue f v fFour smallPoint) ≤ 17) :
    2 ≤ hits f v (joinWords fFour smallPoint wL) + hits f 1 M ∧
    2 ≤ hits f v (joinWords fFour smallPoint wR) + hits f 1 N := by
  have l := sep.loss h2 d a b
  have r := sep.loss h2 d c e
  rw [no_internal] at l r
  rw [glue_five] at left right
  unfold joinWords wL wR at *
  omega

#print axioms suffixApart.bulk
#print axioms suffixApart.shades
#print axioms suffixApart.fork_low

end Kourovka.«20.12»
