/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import rup_store
public import maskwords

/-!
# Kourovka 20.12. Arithmetic on finite signed words
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {a b c u v p q : Alphabet} {n m i j k l r t x y : ℕ}

/-- A generator and its inverse have adjacent codes, starting at zero. -/
def glyph (i : ℕ) : Alphabet :=
  if i%2 = 0 then FreeGroup.of (i/2) else (FreeGroup.of (i/2))⁻¹

def digits : ℕ → ℕ → Alphabet
  | 0,_ => 1
  | n+1,v => glyph (v%16) * digits n (v/16)

theorem digits_mod (n x : ℕ) : digits n (x%16^n) = digits n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',digits,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,ih,digits]

theorem digits_split (m n x : ℕ) :
    digits (m+n) x = digits m x * digits n (x/16^m) := by
  induction m generalizing x with
  | zero => simp [digits]
  | succ m ih =>
    rw [Nat.succ_add,digits,ih,digits,mul_assoc,Nat.div_div_eq_div_mul,pow_succ']

theorem digits_join (m n x y : ℕ) :
    digits (m+n) (x%16^m+16^m*y) = digits m x * digits n y := by
  have p : 0 < (16:ℕ)^m := Nat.pow_pos (by decide)
  rw [digits_split,← digits_mod m (x%16^m+16^m*y),Nat.add_mul_mod_self_left,
    Nat.mod_mod,digits_mod,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (Nat.mod_lt x p),zero_add]

/-- The length is explicit. Unused high digits have no effect on evaluation. -/
structure Tape where
  len : ℕ
  val : ℕ

variable {A B C D : Tape}

def Tape.word (A : Tape) : Alphabet := digits A.len A.val
def Tape.nil : Tape := ⟨0,0⟩
def Tape.single (i : ℕ) : Tape := ⟨1,i⟩

def Tape.join (A B : Tape) : Tape :=
  let p := Nat.pow 16 A.len
  ⟨Nat.add A.len B.len,Nat.add (Nat.mod A.val p) (Nat.mul p B.val)⟩

def Tape.take (A : Tape) (n : ℕ) : Tape := ⟨n,Nat.mod A.val (Nat.pow 16 n)⟩
def Tape.drop (A : Tape) (n : ℕ) : Tape :=
  ⟨Nat.sub A.len n,Nat.div A.val (Nat.pow 16 n)⟩

def Tape.same (A B : Tape) := Nat.beq A.len B.len && Nat.beq A.val B.val

theorem Tape.same_eq (h : A.same B = true) : A = B := by
  cases A;cases B
  simpa [Tape.same,Nat.beq_eq] using h

theorem Tape.join_word (A B : Tape) : (A.join B).word = A.word * B.word :=
  digits_join _ _ _ _

theorem Tape.split (h : n ≤ A.len) : (A.take n).word * (A.drop n).word = A.word := by
  change digits n (A.val%16^n) * digits (A.len-n) (A.val/16^n) = digits A.len A.val
  rw [digits_mod,← digits_split,Nat.add_sub_of_le h]

def Tape.roll (A : Tape) (t : ℕ) : Tape :=
  let k := Nat.mod t (Nat.succ A.len)
  (A.drop k).join (A.take k)

theorem Tape.roll_iff (A : Tape) (t : ℕ) : f (A.roll t).word = 1 ↔ f A.word = 1 := by
  let j := t % (A.len+1)
  have l : j ≤ A.len := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  change f ((A.drop j).join (A.take j)).word = 1 ↔ _
  rw [Tape.join_word,← Tape.split l,map_mul,map_mul]
  exact mul_eq_one_comm

theorem glyph_mate (i : ℕ) : glyph (mateLit i) = (glyph i)⁻¹ := by
  obtain ⟨j,rfl|rfl⟩ : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
  · have a : mateLit (2*j) = 2*j+1 := by simp [mateLit]
    simp [a,glyph,show (2*j+1)/2=j by omega]
  have a : mateLit (2*j+1) = 2*j := by simp [mateLit,Nat.beq_eq]
  simp [a,glyph,show (2*j+1)/2=j by omega]

theorem glyph_mate_bound (h : i<16) : mateLit i < 16 := by
  unfold mateLit
  cases e : Nat.beq (i%2) 0 <;> simp at * <;> omega

def rawRev : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x =>
    let p := Nat.pow 16 n
    Nat.add (Nat.mod (rawRev n (Nat.div x 16)) p) (Nat.mul p (mateLit (Nat.mod x 16)))

theorem rawRev_word (n x : ℕ) : digits n (rawRev n x) = (digits n x)⁻¹ := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    change digits (n+1) (rawRev n (x/16)%16^n+16^n*mateLit (x%16)) = _
    rw [digits_join,ih]
    have h : mateLit (x%16) < 16 := glyph_mate_bound (Nat.mod_lt x (by decide))
    simp only [digits,Nat.mod_eq_of_lt h,glyph_mate,mul_one,mul_inv_rev]

def Tape.rev (A : Tape) : Tape := ⟨A.len,rawRev A.len A.val⟩

theorem Tape.rev_word (A : Tape) : A.rev.word = A.word⁻¹ := rawRev_word _ _

def Tape.turn (A : Tape) (t : ℕ) : Tape :=
  let B := bif Nat.beq (Nat.mod t 2) 0 then A else A.rev
  B.roll (Nat.div t 2)

theorem Tape.turn_iff (A : Tape) (t : ℕ) : f (A.turn t).word = 1 ↔ f A.word = 1 := by
  unfold Tape.turn
  dsimp only
  rw [Tape.roll_iff]
  cases Nat.beq (Nat.mod t 2) 0 <;> simp [Tape.rev_word]

def Tape.read (n : ℕ) : Tape := ⟨Nat.land n 63,Nat.shiftRight n 6⟩

#print axioms digits_mod
#print axioms digits_split
#print axioms digits_join
#print axioms Tape.same_eq
#print axioms Tape.join_word
#print axioms Tape.split
#print axioms Tape.roll_iff
#print axioms glyph_mate
#print axioms glyph_mate_bound
#print axioms rawRev_word
#print axioms Tape.rev_word
#print axioms Tape.turn_iff

end Kourovka.«20.12»
