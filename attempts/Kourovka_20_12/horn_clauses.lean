/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_scope

/-!
# Kourovka 20.12. Verifying the algebraic input clauses
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {a b c u v p q : Alphabet} {n m i j k l r t x y : ℕ}

/-- The first table gives the primitive relator attached to a SAT variable.
The second contains common words used as witnesses. The remaining tables
specify the auxiliary obstructions that must all be proved separately. -/
structure WordBook where
  term : ℕ → Tape
  root : ℕ → Tape
  stop : ℕ → Tape
  scope : ℕ → ℕ
  count : ℕ

variable {Z : WordBook} {P : ℕ → Prop} {M V : ℕ → ℕ}

def WordBook.valid (Z : WordBook) (f : Alphabet →* G) :=
  ∀ i, i < Z.count → excludes f (Z.scope i) (Z.stop i)

def WordBook.rel (Z : WordBook) (f : Alphabet →* G) (i : ℕ) :=
  f (Z.term i).word = 1

def posBit (i : ℕ) := Nat.shiftLeft 1 (Nat.mul 2 i)
def negBit (i : ℕ) := Nat.shiftLeft 1 (Nat.succ (Nat.mul 2 i))
def oppBits (i j : ℕ) := Nat.lor (negBit i) (negBit j)
def hornBits (i j k : ℕ) := Nat.lor (oppBits i j) (posBit k)

theorem posBit_off (h : AllOn (OffLit P) (posBit i)) : ¬ P i := by
  change AllOn (OffLit P) (1 <<< (2*i)) at h
  rw [Nat.shiftLeft_eq,one_mul] at h
  exact OffLit.pos.mp (AllOn.unit_iff.mp h)

theorem negBit_off (h : AllOn (OffLit P) (negBit i)) : P i := by
  change AllOn (OffLit P) (1 <<< (2*i+1)) at h
  rw [Nat.shiftLeft_eq,one_mul] at h
  exact OffLit.neg.mp (AllOn.unit_iff.mp h)

theorem oppBits_off (h : AllOn (OffLit P) (oppBits i j)) : P i ∧ P j :=
  ⟨negBit_off h.left,negBit_off h.right⟩

theorem hornBits_off (h : AllOn (OffLit P) (hornBits i j k)) : (P i ∧ P j) ∧ ¬ P k :=
  ⟨oppBits_off h.left,posBit_off h.right⟩

def WordBook.test (Z : WordBook) (m kind i j k s : ℕ) : Bool :=
  let A := Z.term i
  let B := Z.term j
  bif Nat.blt kind 2 then
    hasBits (hornBits i j k) m &&
      (bif Nat.beq kind 0 then triangleCheck A B (Z.term k) s
       else pivotCheck A B (Z.term k) (Z.root (Nat.land s 16383)) (Nat.shiftRight s 14))
  else
    hasBits (oppBits i j) m && Nat.blt k Z.count &&
      (bif Nat.beq kind 2 then pairCheck A B (Z.stop k) (Z.scope k) s
       else Nat.beq (Z.scope k) 3 && triangleCheck A B (Z.stop k) s)

theorem WordBook.test_sound (h2 : HasUniqueNProd 2 G) (good : Z.valid f)
    (e : Z.test m r i j k t = true) : MaskBan (OffLit (Z.rel f)) m := by
  intro bad
  unfold WordBook.test at e
  dsimp only at e
  cases v : Nat.blt r 2 <;> rw [v] at e
  · simp only [Bool.cond_false,Bool.and_eq_true,Nat.blt_eq] at e
    obtain ⟨⟨sub,lt⟩,eq⟩ := e
    obtain ⟨a,b⟩ := oppBits_off (bad.has sub)
    have d := good k lt
    cases s : Nat.beq r 2 <;> rw [s] at eq
    · change (_ && _) = true at eq
      obtain ⟨sc,tr⟩ := (Bool.and_eq_true _ _).mp eq
      exact d (.inl (Nat.eq_of_beq_eq_true sc)) (triangleCheck_sound h2 tr a b)
    exact pairCheck_sound h2 d eq a b
  simp only [Bool.cond_true,Bool.and_eq_true] at e
  obtain ⟨sub,eq⟩ := e
  obtain ⟨⟨a,b⟩,c⟩ := hornBits_off (bad.has sub)
  apply c
  cases s : Nat.beq r 0 <;> rw [s] at eq
  · exact pivotCheck_sound h2 (D := Z.root (Nat.land t 16383)) (t := Nat.shiftRight t 14) eq a b
  exact triangleCheck_sound h2 (t := t) eq a b

def strictCheck (check : ℕ → Bool) : ℕ → Bool
  | 0 => check 0
  | n+1 => check (n+1)

theorem strictCheck_eq (check : ℕ → Bool) (i : ℕ) : strictCheck check i = check i := by
  cases i <;> rfl

def WordBook.unpack (Z : WordBook) (m s : ℕ) : Bool :=
  Z.test m (Nat.land s 3) (Nat.land (Nat.shiftRight s 2) 4095)
    (Nat.land (Nat.shiftRight s 14) 4095) (Nat.land (Nat.shiftRight s 26) 4095)
    (Nat.shiftRight s 38)

def WordBook.line (Z : WordBook) (M V : ℕ → ℕ) (i : ℕ) : Bool :=
  strictCheck (Z.unpack (M i)) (V i)

theorem WordBook.sound (h2 : HasUniqueNProd 2 G) (good : Z.valid f)
    (ok : segment (Z.line M V) i n = true) : ForbidRange (OffLit (Z.rel f)) M i n := by
  intro j lo hi
  have e := segment_at ok lo hi
  rw [WordBook.line,strictCheck_eq,WordBook.unpack] at e
  exact WordBook.test_sound h2 good e

#print axioms posBit_off
#print axioms negBit_off
#print axioms oppBits_off
#print axioms hornBits_off
#print axioms WordBook.test_sound
#print axioms strictCheck_eq
#print axioms WordBook.sound

end Kourovka.«20.12»
