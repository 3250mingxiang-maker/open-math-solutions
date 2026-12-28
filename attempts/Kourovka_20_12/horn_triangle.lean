/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import horn_words

/-!
# Kourovka 20.12. Cancellation diagrams for three relators
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {a b c u v p q : Alphabet} {n m i j k l r t x y : ℕ}

variable {A B C D : Tape}

def Tape.copies (A : Tape) : ℕ → Tape
  | 0 => A
  | n+1 => A.join (A.copies n)

theorem Tape.copies_word (A : Tape) (n : ℕ) : (A.copies n).word = A.word^(n+1) := by
  induction n with
  | zero => simp [Tape.copies]
  | succ n ih => rw [Tape.copies,Tape.join_word,ih,pow_succ' _ (n+1)]

/-- The low six bits select the shift and orientation of the root. -/
def Tape.variant (A : Tape) (t : ℕ) :=
  (A.turn (Nat.land t 63)).copies (Nat.shiftRight t 6)

theorem Tape.variant_iff (h : HasUniqueNProd 2 G) (A : Tape) (t : ℕ) :
    f (A.variant t).word = 1 ↔ f A.word = 1 := by
  classical
  unfold Tape.variant
  rw [Tape.copies_word,map_pow,← Tape.turn_iff A (Nat.land t 63)]
  constructor
  · exact fun e => by_contra fun ne => positive_power_ne h ne (Nat.zero_lt_succ _) e
  intro e
  rw [e,one_pow]

/-- Trimming matching ends is conjugation, with an explicit length. -/
def Tape.wraps (A C : Tape) (j : ℕ) : Bool :=
  bif Nat.beq j 0 then A.same C else
    Nat.ble j A.len && ((A.take j).rev.same ((A.drop j).drop C.len)) &&
      Nat.ble C.len (A.drop j).len && ((A.drop j).take C.len).same C

theorem Tape.wraps_iff (e : A.wraps C j = true) : f A.word = 1 ↔ f C.word = 1 := by
  unfold Tape.wraps at e
  cases s : Nat.beq j 0 <;> rw [s] at e
  · change (_ && _) = true at e
    simp only [Bool.and_eq_true,Nat.ble_eq] at e
    obtain ⟨⟨⟨le,rev⟩,lc⟩,mid⟩ := e
    have hr := Tape.same_eq rev
    have hm := Tape.same_eq mid
    rw [← Tape.split le,← Tape.split lc,← hr,hm,Tape.rev_word,map_mul,map_mul,map_inv,
      ← mul_assoc,mul_inv_eq_one,mul_eq_left]
  rw [Tape.same_eq e]

/-- If the two oriented words start in inverse pieces, multiplying
a cyclic shift of the second by the first removes both pieces. -/
def Tape.triangle (A B C : Tape) (k j : ℕ) : Bool :=
  Nat.ble k A.len && Nat.ble k B.len && ((A.take k).rev.same (B.take k)) &&
    (((B.drop k).join (A.drop k)).wraps C j)

theorem Tape.triangle_sound (h : A.triangle B C k j = true)
    (ha : f A.word = 1) (hb : f B.word = 1) : f C.word = 1 := by
  simp only [Tape.triangle,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨la,lb⟩,eq⟩,w⟩ := h
  rw [← Tape.split la,map_mul] at ha
  rw [← Tape.split lb,← Tape.same_eq eq,Tape.rev_word,map_mul,map_inv,inv_mul_eq_one] at hb
  apply (Tape.wraps_iff w).mp
  rw [Tape.join_word,map_mul,← hb]
  exact ha

def triangleCheck (A B C : Tape) (s : ℕ) : Bool :=
  let a := A.variant (Nat.land s 2047)
  let b := B.variant (Nat.land (Nat.shiftRight s 11) 2047)
  let c := C.variant (Nat.land (Nat.shiftRight s 22) 2047)
  a.triangle b c (Nat.land (Nat.shiftRight s 33) 63) (Nat.shiftRight s 39)

theorem triangleCheck_sound (h2 : HasUniqueNProd 2 G)
    (e : triangleCheck A B C t = true) (ha : f A.word = 1) (hb : f B.word = 1) :
    f C.word = 1 := by
  have a := (A.variant_iff (f := f) h2 (Nat.land t 2047)).mpr ha
  have b := (B.variant_iff (f := f) h2 (Nat.land (Nat.shiftRight t 11) 2047)).mpr hb
  exact (C.variant_iff h2 (Nat.land (Nat.shiftRight t 22) 2047)).mp
    (Tape.triangle_sound (k := Nat.land (Nat.shiftRight t 33) 63) (j := Nat.shiftRight t 39)
      e a b)

#print axioms Tape.copies_word
#print axioms Tape.variant_iff
#print axioms Tape.wraps_iff
#print axioms Tape.triangle_sound
#print axioms triangleCheck_sound

end Kourovka.«20.12»
