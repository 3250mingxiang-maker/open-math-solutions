/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import packing

/-!
# Kourovka 20.12. Checking one of the short forbidden words in three bases
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

variable {a b : Alphabet}

/-- The first exponent is always positive. -/
def banShape (a b : Alphabet) (tag m n : ℕ) : Alphabet :=
  match tag with
  | 0 => a^(m+1)*b^n
  | 1 => a^(m+1)*b*(a^(n+1))⁻¹*b⁻¹
  | 2 => a^(m+1)*b*a^(n+1)*b⁻¹
  | 3 => a^(m+1)*b*(a^n)⁻¹*b
  | _ => a^((m+1)+n)*b*a^n*b

omit [DecidableEq G] in
theorem banShape_ne (h : Beyond (f a) (f b)) (tag m n : ℕ) :
    f (banShape a b tag m n) ≠ 1 := by
  match tag with
  | 0 => simpa only [banShape,map_mul,map_pow] using h.plus (Nat.zero_lt_succ m) n
  | 1 => simpa only [banShape,map_mul,map_pow,map_inv] using
      h.straight (Nat.zero_lt_succ m) (Nat.zero_lt_succ n)
  | 2 => simpa only [banShape,map_mul,map_pow,map_inv] using
      h.reverse (Nat.zero_lt_succ m) (Nat.zero_lt_succ n)
  | 3 => simpa only [banShape,map_mul,map_pow,map_inv] using h.twice (Nat.zero_lt_succ m) n
  | k+4 => simpa only [banShape,map_mul,map_pow] using h.different (Nat.zero_lt_succ m) n

def banFirst (tag : ℕ) : Alphabet := if tag = 0 then wx else if tag = 1 then wy else wx⁻¹*wy
def banSecond (tag : ℕ) : Alphabet := if tag = 1 then wx else wy
def signWord (tag : ℕ) (a : Alphabet) := if tag % 2 = 0 then a else a⁻¹

omit [DecidableEq G] in
theorem ban_beyond (h : Directions (f wx) (f wy)) (i j : ℕ) :
    Beyond (f (banFirst i)) (f (signWord j (banSecond i))) := by
  have d : Beyond (f (banFirst i)) (f (banSecond i)) := by
    by_cases z : i = 0
    · simpa only [z,banFirst,banSecond,zero_ne_one,↓reduceIte] using h.one
    by_cases k : i = 1
    · simpa only [k,banFirst,banSecond,one_ne_zero,↓reduceIte] using h.two
    simpa only [banFirst,banSecond,z,k,↓reduceIte,map_mul,map_inv] using h.three
  unfold signWord
  split
  · exact d
  rw [map_inv];exact d.flip

/-- Mixed radices 3, 2, 5, 32, 32 followed by the exponent minus one.
All codes decode to valid obstructions, including codes never generated. -/
def banned (t : ℕ) : Alphabet :=
  (banShape (banFirst (t%3)) (signWord (t/3) (banSecond (t%3)))
    (t/6%5) (t/30%32) (t/960%32)) ^ (t/30720 + 1)

omit [DecidableEq G] in
theorem banned_ne (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy)) (t : ℕ) :
    f (banned t) ≠ 1 := by
  classical
  rw [banned,map_pow]
  exact positive_power_ne h2 (banShape_ne (ban_beyond d _ _) _ _ _) (Nat.zero_lt_succ _)

#print axioms banShape_ne
#print axioms ban_beyond
#print axioms banned_ne

end Kourovka.«20.12»
