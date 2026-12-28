/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_substitute
public import ascending

/-!
# Kourovka 20.12. Which pair still generates after elimination
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {a b c u v p q : Alphabet} {n m i j k l r t x y : ℕ}

variable {A B C D : Tape}

def pairLeft (s : ℕ) := bif Nat.beq s 0 then 1 else 0
def pairRight (s : ℕ) := bif Nat.beq s 2 then 1 else 2

def freePair (f : Alphabet →* G) (s : ℕ) :=
  middleGroup (f (FreeGroup.of (pairLeft s))) (f (FreeGroup.of (pairRight s)))

/-- Scope 3 is unconditional. The other indices record which generator
is omitted from the generating pair. -/
def Scope (f : Alphabet →* G) (s : ℕ) :=
  s = 3 ∨ freePair f s = trio (f wx) (f wy) (f wu)

def usesPair (s : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x =>
    let a := Nat.div (Nat.mod x 16) 2
    (Nat.beq a (pairLeft s) || Nat.beq a (pairRight s)) &&
      usesPair s n (Nat.div x 16)

theorem usesPair_mem (f : Alphabet →* G) (e : usesPair t n x = true) :
    f (digits n x) ∈ freePair f t := by
  induction n generalizing x with
  | zero => rw [digits,map_one];exact Subgroup.one_mem _
  | succ n ih =>
    rw [usesPair] at e
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at e
    have good : f (FreeGroup.of (x%16/2)) ∈ freePair f t := by
      have e_left := e.1
      change x%16/2 = pairLeft t ∨ x%16/2 = pairRight t at e_left
      rcases e_left with h|h
      · rw [h]
        exact middle_x _ _
      rw [h]
      exact middle_y _ _
    rw [digits,map_mul]
    refine Subgroup.mul_mem _ ?_ (ih e.2)
    unfold glyph
    split
    · exact good
    rw [map_inv]
    exact Subgroup.inv_mem _ good

theorem trio_subset {x y u : G} {J : Subgroup G} (a : x ∈ J) (b : y ∈ J) (c : u ∈ J) :
    trio x y u ≤ J := by
  apply (Subgroup.closure_le J).mpr
  simp [Set.insert_subset_iff,a,b,c]

theorem recover_scope (h : t < 3) (a : f (glyph (2*t)) ∈ freePair f t) :
    Scope f t := by
  right
  interval_cases t
  · change f wx ∈ middleGroup (f wy) (f wu) at a
    exact le_antisymm (middle_le (trioY _ _ _) (trioU _ _ _))
      (trio_subset a (middle_x _ _) (middle_y _ _))
  · change f wy ∈ middleGroup (f wx) (f wu) at a
    exact le_antisymm (middle_le (trioX _ _ _) (trioU _ _ _))
      (trio_subset (middle_x _ _) a (middle_y _ _))
  change f wu ∈ middleGroup (f wx) (f wy) at a
  exact le_antisymm (middle_le (trioX _ _ _) (trioY _ _ _))
    (trio_subset (middle_x _ _) (middle_y _ _) a)

def Tape.scopeTest (A : Tape) (s : ℕ) : Bool :=
  Nat.beq s 3 || (Nat.blt s 3 && Nat.beq A.lead (Nat.mul 2 s) &&
    usesPair s A.tail.len A.tail.val)

theorem Tape.scopeTest_sound (ha : 0 < A.len) (e : f A.word = 1)
    (ok : A.scopeTest t = true) : Scope f t := by
  simp only [Tape.scopeTest,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ok
  rcases ok with h|⟨⟨le,head⟩,us⟩
  · exact .inl h
  rw [Tape.unfold_word ha,map_mul,mul_eq_one_iff_eq_inv,head] at e
  apply recover_scope le
  change f (glyph (2*t)) = (f A.tail.word)⁻¹ at e
  rw [e]
  exact Subgroup.inv_mem _ (usesPair_mem f us)

def excludes (f : Alphabet →* G) (s : ℕ) (D : Tape) := Scope f s → f D.word ≠ 1

def pairCheck (A B D : Tape) (s t : ℕ) : Bool :=
  let P := A.turn (Nat.land t 63)
  Nat.blt 0 P.len && P.scopeTest s && (P.act B).denotes D (Nat.shiftRight t 6)

theorem pairCheck_sound (h2 : HasUniqueNProd 2 G) (d : excludes f n D)
    (e : pairCheck A B D n t = true) (ha : f A.word = 1) (hb : f B.word = 1) : False := by
  unfold pairCheck at e
  dsimp only at e
  simp only [Bool.and_eq_true,Nat.blt_eq] at e
  obtain ⟨⟨pos,s⟩,r⟩ := e
  have p := (A.turn_iff (f := f) (Nat.land t 63)).mpr ha
  apply d (Tape.scopeTest_sound pos p s)
  rw [← Tape.denotes_iff h2 r,Tape.act_word pos p B,hb]

#print axioms usesPair_mem
#print axioms trio_subset
#print axioms recover_scope
#print axioms Tape.scopeTest_sound
#print axioms pairCheck_sound

end Kourovka.«20.12»
