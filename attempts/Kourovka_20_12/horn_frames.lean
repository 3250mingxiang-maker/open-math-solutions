/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_clauses

/-!
# Kourovka 20.12. Explicit changes of generators and ascending relators
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {a b c u v p q : Alphabet} {n m i j k l r t x y : ℕ}
variable {A B C : Finset G} {D : Tape}

/-- A signed word in a pair, with two bits per letter. -/
def pairBuild (a b : Alphabet) : ℕ → ℕ → Alphabet
  | 0,_ => 1
  | n+1,z => signWord z (if z%4 < 2 then a else b) * pairBuild a b n (z/4)

def pairAt (a b : Alphabet) (k : ℕ) : Alphabet := pairBuild a b (k%16) (k/16)

omit [DecidableEq G] in
theorem pairBuild_mem (f : Alphabet →* G) (a b : Alphabet) (n z : ℕ) :
    f (pairBuild a b n z) ∈ middleGroup (f a) (f b) := by
  induction n generalizing z with
  | zero => rw [pairBuild,map_one];exact Subgroup.one_mem _
  | succ n ih =>
    rw [pairBuild,map_mul]
    refine Subgroup.mul_mem _ ?_ (ih _)
    have h : f (if z%4 < 2 then a else b) ∈ middleGroup (f a) (f b) := by
      split
      · exact middle_x _ _
      exact middle_y _ _
    unfold signWord
    split
    · exact h
    rw [map_inv]
    exact Subgroup.inv_mem _ h

omit [DecidableEq G] in
theorem pairAt_mem (f : Alphabet →* G) (a b : Alphabet) (k : ℕ) :
    f (pairAt a b k) ∈ middleGroup (f a) (f b) := pairBuild_mem _ _ _ _ _

omit [DecidableEq G] in
theorem pairAt_generate (f : Alphabet →* G)
    (e : pairAt (pairAt a b i) (pairAt a b j) k = a)
    (g : pairAt (pairAt a b i) (pairAt a b j) l = b) :
    middleGroup (f (pairAt a b i)) (f (pairAt a b j)) = middleGroup (f a) (f b) := by
  refine le_antisymm (middle_le (pairAt_mem _ _ _ _) (pairAt_mem _ _ _ _)) (middle_le ?_ ?_)
  · simpa only [e] using pairAt_mem f (pairAt a b i) (pairAt a b j) k
  simpa only [g] using pairAt_mem f (pairAt a b i) (pairAt a b j) l

/-- Parameter zero tests a trivial generator. A positive parameter
compares a conjugate with a signed power of the same generator. -/
def frameRel (a b : Alphabet) (n s : ℕ) : Alphabet :=
  if n = 0 then a else b⁻¹ * a * b * (signWord s (a^n))⁻¹

theorem Normal43.frame_ne (h : Normal43 A (f wx) (f wy) (f wu) C)
    (e : middleGroup (f a) (f b) = trio (f wx) (f wy) (f wu)) (n s : ℕ) :
    f (frameRel a b n s) ≠ 1 := by
  intro r
  unfold frameRel at r
  split at r
  · exact h.no_preserved_pair e (.inl (by rw [r,mul_one,one_mul]))
  rename_i ne
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_inv,mul_assoc,inv_mul_eq_iff_eq_mul] at r
  apply h.no_ascending e (Nat.pos_of_ne_zero ne)
  rw [PowerRatio,pow_one]
  unfold signWord at r
  split at r
  · rw [map_pow] at r;exact .inl r
  rw [map_inv,map_pow] at r
  exact .inr r

/-- Four signed words give a new pair and the inverse change of generators.
The check is in the free group. In particular it requires no presentation
of the ambient group. -/
def frameTest (s : ℕ) (D : Tape) (t : ℕ) : Bool :=
  let a : Alphabet := FreeGroup.of (pairLeft s)
  let b : Alphabet := FreeGroup.of (pairRight s)
  let u := pairAt a b (t%4294967296)
  let v := pairAt a b (t/4294967296%4294967296)
  let m := t / 340282366920938463463374607431768211456
  decide (s ≠ 3 ∧
    pairAt u v (t/18446744073709551616%4294967296) = a ∧
    pairAt u v (t/79228162514264337593543950336%4294967296) = b ∧
    turnRel (frameRel u v (m%32) (m/32)) (m/64) = D.word)

theorem frameTest_sound (h : Normal43 A (f wx) (f wy) (f wu) C)
    (e : frameTest n D t = true) : excludes f n D := by
  unfold frameTest at e
  dsimp only at e
  obtain ⟨ne,u,v,eq⟩ := of_decide_eq_true e
  have g := pairAt_generate f u v
  intro s w
  have gen := g.trans (s.resolve_left ne)
  rw [← eq,turnRel_eval] at w
  exact h.frame_ne gen _ _ w

#print axioms pairBuild_mem
#print axioms pairAt_mem
#print axioms pairAt_generate
#print axioms Normal43.frame_ne
#print axioms frameTest_sound

end Kourovka.«20.12»
