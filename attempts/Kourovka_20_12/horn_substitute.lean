/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_triangle

/-!
# Kourovka 20.12. Generator elimination on signed words
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {a b c u v p q : Alphabet} {n m i j k l r t x y : ℕ}

variable {A B C D R S : Tape}

/-- Push one letter on the left, performing the one possible cancellation. -/
def Tape.push (A : Tape) (i : ℕ) : Tape :=
  bif Nat.blt 0 A.len && Nat.beq (Nat.mod A.val 16) (mateLit i) then
    ⟨Nat.sub A.len 1,Nat.div A.val 16⟩
  else ⟨Nat.succ A.len,Nat.add i (Nat.mul 16 A.val)⟩

theorem Tape.push_word (h : i < 16) (A : Tape) :
    (A.push i).word = glyph i * A.word := by
  unfold Tape.push
  cases e : Nat.blt 0 A.len && Nat.beq (Nat.mod A.val 16) (mateLit i)
  · change digits (A.len+1) (i+16*A.val) = _
    rw [digits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt h,zero_add]
    rfl
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at e
  obtain ⟨n,x⟩ := A
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl 0) e.1)
  | succ n =>
    have eq : x%16 = mateLit i := e.2
    change digits n (x/16) = glyph i * digits (n+1) x
    rw [digits,eq,glyph_mate,mul_inv_cancel_left]

def place : ℕ → ℕ → Tape → Tape
  | 0,_,A => A
  | n+1,x,A => (place n (Nat.div x 16) A).push (Nat.mod x 16)

theorem place_word (m x : ℕ) (A : Tape) : (place m x A).word = digits m x * A.word := by
  induction m generalizing x with
  | zero => simp [digits,place]
  | succ n ih =>
    rw [place,Tape.push_word (i := Nat.mod x 16) (Nat.mod_lt x (by decide)),ih,digits,mul_assoc]
    rfl

/-- A substitution and the substitution for the opposite letter are
provided together. Their consistency is a premise of the soundness lemma. -/
def replaceAt (i : ℕ) (R S : Tape) : ℕ → ℕ → Tape
  | 0,_ => Tape.nil
  | n+1,x =>
    let v := Nat.mod x 16
    let z := replaceAt i R S n (Nat.div x 16)
    bif Nat.beq v i then place R.len R.val z else
      bif Nat.beq v (mateLit i) then place S.len S.val z else z.push v

theorem replaceAt_word (hr : f R.word = f (glyph i)) (hs : f S.word = f (glyph (mateLit i)))
    (n x : ℕ) : f (replaceAt i R S n x).word = f (digits n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [replaceAt,digits,map_mul]
    cases a : Nat.beq (Nat.mod x 16) i <;> simp only [Bool.cond_true,Bool.cond_false]
    · cases b : Nat.beq (Nat.mod x 16) (mateLit i) <;> simp only [Bool.cond_true,Bool.cond_false]
      · rw [Tape.push_word (i := Nat.mod x 16) (Nat.mod_lt x (by decide)),map_mul,ih]
        rfl
      rw [place_word,map_mul,ih]
      have e : x%16 = mateLit i := Nat.eq_of_beq_eq_true b
      rw [e,← hs]
      rfl
    rw [place_word,map_mul,ih]
    have e : x%16 = i := Nat.eq_of_beq_eq_true a
    rw [e,← hr]
    rfl

def Tape.lead (A : Tape) : ℕ := Nat.mod A.val 16
def Tape.tail (A : Tape) : Tape := ⟨Nat.sub A.len 1,Nat.div A.val 16⟩
def Tape.act (A B : Tape) := replaceAt A.lead A.tail.rev A.tail B.len B.val

theorem Tape.unfold_word (h : 0 < A.len) : A.word = glyph A.lead * A.tail.word := by
  obtain ⟨n,x⟩ := A
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl 0) h)
  | succ n => rfl

theorem Tape.act_word (h : 0 < A.len) (e : f A.word = 1) (B : Tape) :
    f (A.act B).word = f B.word := by
  rw [Tape.unfold_word h,map_mul,mul_eq_one_iff_eq_inv] at e
  apply replaceAt_word
  · rw [Tape.rev_word,map_inv,e]
  rw [glyph_mate,map_inv,e,inv_inv]

/-- After substitution the two reduced words may be powers of different
conjugates of the same shorter word, with either orientation. -/
def Tape.denotes (A C : Tape) (t : ℕ) : Bool :=
  A.wraps (C.variant (Nat.land t 2047)) (Nat.shiftRight t 11)

theorem Tape.denotes_iff (h2 : HasUniqueNProd 2 G) (e : A.denotes C t = true) :
    f A.word = 1 ↔ f C.word = 1 := by
  unfold Tape.denotes at e
  exact (Tape.wraps_iff e).trans (Tape.variant_iff h2 _ _)

def pivotCheck (A B C D : Tape) (s : ℕ) : Bool :=
  let P := A.turn (Nat.land s 63)
  Nat.blt 0 P.len && (P.act B).denotes D (Nat.land (Nat.shiftRight s 6) 131071) &&
    (P.act C).denotes D (Nat.shiftRight s 23)

theorem pivotCheck_sound (h2 : HasUniqueNProd 2 G) (e : pivotCheck A B C D t = true)
    (ha : f A.word = 1) (hb : f B.word = 1) : f C.word = 1 := by
  unfold pivotCheck at e
  dsimp only at e
  simp only [Bool.and_eq_true,Nat.blt_eq] at e
  obtain ⟨⟨pos,a⟩,b⟩ := e
  have p := (A.turn_iff (f := f) (Nat.land t 63)).mpr ha
  rw [← Tape.act_word pos p C,Tape.denotes_iff h2 b,← Tape.denotes_iff h2 a,
    Tape.act_word pos p B,hb]

#print axioms Tape.push_word
#print axioms place_word
#print axioms replaceAt_word
#print axioms Tape.unfold_word
#print axioms Tape.act_word
#print axioms Tape.denotes_iff
#print axioms pivotCheck_sound

end Kourovka.«20.12»
