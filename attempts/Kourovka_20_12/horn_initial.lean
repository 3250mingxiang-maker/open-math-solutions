/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_hits

/-!
# Kourovka 20.12. The initial unit and binary exclusions
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {f : Alphabet →* G}
variable {a b c h p x y u v w : G} {Z : WordBook} {M V : ℕ → ℕ}
variable {i j k l n m r s t : ℕ} {z : Bool}

def forbidSeed (z : Bool) (Z : WordBook) (m k a b e : ℕ) : Bool :=
  if k < 8 then
    hasBits (oppBits a b) m &&
    blocksWatch z (watchPair k).1 (e%64) (Z.term a) (e/4096%4096) &&
    blocksWatch z (watchPair k).2 (e/64%64) (Z.term b) (e/16777216)
  else
    hasBits (negBit a) m &&
      (if k = 8 then colMatch z (e%64) (e/64%64) (Z.term a) (e/4096)
       else noRel (Z.term a) e)

theorem forbidSeed_sound (d : ParallelGrid f z) (ok : forbidSeed z Z m k i j t = true) :
    MaskBan (OffLit (Z.rel f)) m := by
  intro h
  unfold forbidSeed at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨sub,a⟩,b⟩ := ok
    obtain ⟨hi,hj⟩ := oppBits_off (h.has sub)
    exact (d.watch k).elim (blocksWatch_sound d a hi) (blocksWatch_sound d b hj)
  obtain ⟨sub,g⟩ := (Bool.and_eq_true _ _).mp ok
  have ne := negBit_off (h.has sub)
  split at g
  · exact colMatch_sound d g ne
  exact noRel_sound d.data g ne

def seedLine (z : Bool) (Z : WordBook) (M V : ℕ → ℕ) (i : ℕ) : Bool :=
  let v := V i
  forbidSeed z Z (M i) (v%16) (v/16%4096) (v/65536%4096) (v/268435456)

theorem seedLine_sound (d : ParallelGrid f z) (ok : segment (seedLine z Z M V) i n = true) :
    ForbidRange (OffLit (Z.rel f)) M i n := by
  intro j lo hi
  have e := segment_at ok lo hi
  simp only [seedLine] at e
  exact forbidSeed_sound d e

/-- A base-variable with a negative unit in the verified interval cannot hold. -/
def knownUnit (M : ℕ → ℕ) (start len i j : ℕ) : Bool :=
  decide (start ≤ j ∧ j < start+len) && hasBits (M j) (negBit i)

theorem knownUnit_neq {P : ℕ → Prop}
    (proved : ForbidRange (OffLit P) M k n) (e : knownUnit M k n i j = true) : ¬ P i := by
  simp only [knownUnit,Bool.and_eq_true,decide_eq_true_eq] at e
  intro h
  apply proved j e.1.1 e.1.2
  refine AllOn.has ?_ e.2
  change AllOn (OffLit P) (1 <<< (2*i+1))
  rw [Nat.shiftLeft_eq,one_mul]
  exact AllOn.unit_iff.mpr (OffLit.neg.mpr h)

/-- The zeroth row is a true unit at a trivial word. -/
def anchorTest (Z : WordBook) (M : ℕ → ℕ) :=
  hasBits (posBit 1) (M 0) && decide ((Z.term 1).word = 1)

omit [DecidableEq G] in
theorem anchorTest_sound (f : Alphabet →* G) (ok : anchorTest Z M = true) :
    ForbidRange (OffLit (Z.rel f)) M 0 1 := by
  intro j lo hi h
  have e : j = 0 := by omega
  subst j
  simp only [anchorTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply posBit_off (h.has ok.1)
  rw [WordBook.rel,ok.2,map_one]

#print axioms forbidSeed_sound
#print axioms seedLine_sound
#print axioms knownUnit_neq
#print axioms anchorTest_sound

end Kourovka.«20.12»
