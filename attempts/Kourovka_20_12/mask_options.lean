/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import maskwords

/-!
# Kourovka 20.12. Resolution against disjunctions of positive conjunctions
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {P : ℕ → Prop} {m n i j k x y : ℕ} {s t : List ℕ}

variable {M : ℕ → ℕ} {D : ℕ → List ℕ} {src : ℕ → ℕ}

def AnyMask (P : ℕ → Prop) (s : List ℕ) := ∃ a ∈ s, AllOn P a

def atomMask : List ℕ → ℕ
  | [] => 0
  | i :: r => 2^i ||| atomMask r

theorem Together.mask_on (h : Together P s) : AllOn P (atomMask s) := by
  induction s with
  | nil => exact AllOn.zero P
  | cons a s ih =>
    exact (AllOn.unit_iff.mpr (h a (by simp))).join
      (ih (fun i e => h _ (List.mem_cons_of_mem a e)))

/-- A reference is an earlier proof forbidding a submask of the
conjunction currently under consideration. -/
def coverMasks (M : ℕ → ℕ) (n m : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: r, c =>
    let j := c % 32768
    decide (j < n) && withinMask (M j) (m ||| a) && coverMasks M n m r (c / 32768)

theorem coverMasks_imp (h : ForbidRange P M 0 n) (ok : coverMasks M n m s k = true)
    (valid : AnyMask P s) : MaskBan P m := by
  induction s generalizing k with
  | nil => simp [AnyMask] at valid
  | cons a s ih =>
    simp only [coverMasks,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨b,hb,p⟩ := valid
    rcases List.mem_cons.mp hb with e|e
    · subst b
      exact fun z => h.start ok.1.1 ((z.join p).submask ok.1.2)
    exact ih ok.2 ⟨b,e,p⟩

def optionLine (M : ℕ → ℕ) (D : ℕ → List ℕ) (src : ℕ → ℕ) (i : ℕ) : Bool :=
  coverMasks M i (M i) (D (src i % 32)) (src i / 32)

theorem optionLine_imp (before : ForbidRange P M 0 i) (ok : optionLine M D src i = true)
    (valid : ∀ j, AnyMask P (D j)) : MaskBan P (M i) :=
  coverMasks_imp before ok (valid _)

theorem optionLines (before : ForbidRange P M 0 i)
    (ok : segment (optionLine M D src) i n = true)
    (valid : ∀ j, AnyMask P (D j)) : ForbidRange P M 0 (i+n) := by
  induction n with
  | zero => exact before
  | succ n ih =>
    rw [segment,Bool.and_eq_true] at ok
    have h := ih ok.1
    rw [Nat.add_succ]
    exact h.chain (m := 1) (by
      intro j a b
      have e : j = i+n := by omega
      rw [e]
      exact optionLine_imp h ok.2 valid)

#print axioms Together.mask_on
#print axioms coverMasks_imp
#print axioms optionLine_imp
#print axioms optionLines

end Kourovka.«20.12»
