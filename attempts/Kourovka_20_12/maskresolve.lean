/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import masklogic

/-!
# Kourovka 20.12. A kernel checker for finite proofs by covering clauses
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {P : ℕ → Prop} {m n i j k x y : ℕ} {s t : List ℕ}

variable {M : ℕ → ℕ} {D : ℕ → List ℕ}

/-- A range of masks all forbidden by the current equations. -/
def ForbidRange (P : ℕ → Prop) (M : ℕ → ℕ) (i n : ℕ) :=
  ∀ j, i ≤ j → j < i+n → MaskBan P (M j)

theorem ForbidRange.chain (h : ForbidRange P M i n) (k : ForbidRange P M (i+n) m) :
    ForbidRange P M i (n+m) := by
  intro j a b
  by_cases l : j < i+n
  · exact h _ a l
  exact k _ (by omega) (by omega)

theorem ForbidRange.start (h : ForbidRange P M 0 n) (k : i < n) : MaskBan P (M i) :=
  h _ (Nat.zero_le i) (by omega)

theorem ForbidRange.done (h : ForbidRange P M 0 (n+1)) (e : M n = 0) : False := by
  have k := h.start (Nat.lt_succ_self n)
  rw [e] at k
  exact k (AllOn.zero _)

/-- Each 15-bit field points to a strictly earlier mask. The order
of the fields is that of the literals in the covering clause. -/
def coverBits (M : ℕ → ℕ) (n m : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | i :: s, k =>
    let j := k % 32768
    decide (j < n) && withinMask (M j) (m ||| 2^i) && coverBits M n m s (k / 32768)

theorem coverBits_imp (before : ForbidRange P M 0 n) (h : coverBits M n m s k = true) :
    ∀ i ∈ s, ∃ v, MaskBan P v ∧ withinMask v (m ||| 2^i) = true := by
  induction s generalizing k with
  | nil => simp
  | cons a s ih =>
    simp only [coverBits,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|b
    · exact ⟨_,before.start h.1.1,h.1.2⟩
    exact ih h.2 _ b

def coverLine (M : ℕ → ℕ) (D : ℕ → List ℕ) (n k : ℕ) :=
  coverBits M n (M n) (D (k%32)) (k/32)

theorem coverLine_imp (before : ForbidRange P M 0 n) (h : coverLine M D n k = true)
    (valid : ∀ i, AnyOn P (D i)) : MaskBan P (M n) :=
  MaskBan.learn (valid _) (coverBits_imp before h)

/-- The data themselves are untrusted. Checking a segment has no
logical dependence on the proofs of earlier segments. -/
def coverRun (M : ℕ → ℕ) (D : ℕ → List ℕ) (data : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => coverRun M D data start n && coverLine M D (start+n) (data (start+n))

theorem coverRun_imp {data : ℕ → ℕ} (valid : ∀ i, AnyOn P (D i)) (before : ForbidRange P M 0 i)
    (h : coverRun M D data i n = true) : ForbidRange P M 0 (i+n) := by
  induction n with
  | zero => exact before
  | succ n ih =>
    rw [coverRun,Bool.and_eq_true] at h
    have prior := ih h.1
    intro j _ b
    by_cases l : j < i+n
    · exact prior.start l
    rw [show j = i+n by omega]
    exact coverLine_imp prior h.2 valid

#print axioms ForbidRange.chain
#print axioms ForbidRange.start
#print axioms ForbidRange.done
#print axioms coverBits_imp
#print axioms coverLine_imp
#print axioms coverRun_imp

end Kourovka.«20.12»
