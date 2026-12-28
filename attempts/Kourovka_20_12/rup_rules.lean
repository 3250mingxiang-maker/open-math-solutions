/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import maskpages

/-!
# Kourovka 20.12. Propagation with explicit earlier clauses
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {P : ℕ → Prop} {m n i j k x y : ℕ} {s t : List ℕ}

/-- Bit 2i stands for a positive literal. The predicate at a bit
means that this literal is false. Thus MaskBan says the clause holds. -/
def OffLit (P : ℕ → Prop) (i : ℕ) :=
  if i % 2 = 0 then ¬ P (i / 2) else P (i / 2)

def mateLit (i : ℕ) :=
  bif Nat.beq (i % 2) 0 then Nat.succ i else i - 1

theorem OffLit.pos : OffLit P (2*i) ↔ ¬ P i := by
  simp [OffLit]

theorem OffLit.neg : OffLit P (2*i+1) ↔ P i := by
  simp [OffLit,show (2*i+1)/2 = i by omega]

theorem OffLit.other (h : ¬ OffLit P i) : OffLit P (mateLit i) := by
  have alt : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
  obtain ⟨j,rfl|rfl⟩ := alt
  · have t : mateLit (2*j) = 2*j+1 := by simp [mateLit]
    rw [t,OffLit.neg]
    exact not_not.mp fun x => h (OffLit.pos.mpr x)
  have t : mateLit (2*j+1) = 2*j := by simp [mateLit,Nat.beq_eq]
  rw [t,OffLit.pos]
  exact fun x => h (OffLit.neg.mpr x)

def hasBits (x y : ℕ) := Nat.beq (Nat.lor x y) y

theorem AllOn.has (h : AllOn P y) (ok : hasBits x y = true) : AllOn P x := by
  have e : x ||| y = y := Nat.eq_of_beq_eq_true ok
  exact AllOn.left (e.symm ▸ h : AllOn P (x ||| y))

theorem AllOn.propagate (h : AllOn (OffLit P) y)
    (c : MaskBan (OffLit P) m)
    (sub : hasBits m (Nat.lor y (Nat.shiftLeft 1 i)) = true) :
    AllOn (OffLit P) (Nat.lor y (Nat.shiftLeft 1 (mateLit i))) := by
  change AllOn (OffLit P) (y ||| (1 <<< mateLit i))
  change hasBits m (y ||| (1 <<< i)) = true at sub
  rw [Nat.shiftLeft_eq,one_mul]
  rw [Nat.shiftLeft_eq,one_mul] at sub
  exact h.add (OffLit.other fun v => c ((h.add v).has sub))

/-- Evaluate an index before accessing the shared clause table. -/
def fetch (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | n+1 => M (n+1)

theorem fetch_eq (M : ℕ → ℕ) (i : ℕ) : fetch M i = M i := by cases i <;> rfl

variable {M : ℕ → ℕ}

/-- Each field contains a 20-bit index and a 13-bit literal.
The last index is unaccompanied. The bound on the recursion
limits only which proof fragments this checker can accept. -/
def rup (M : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, m, v =>
    let j := Nat.land v 1048575
    let c := fetch M j
    Nat.blt j i &&
      (bif Nat.ble v 1048575 then hasBits c m else
        let l := Nat.land (Nat.shiftRight v 20) 8191
        hasBits c (Nat.lor m (Nat.shiftLeft 1 l)) &&
          rup M i n (Nat.lor m (Nat.shiftLeft 1 (mateLit l))) (Nat.shiftRight v 33))

theorem rup_sound (prev : ForbidRange (OffLit P) M 0 i)
    (ok : rup M i n m k = true) : MaskBan (OffLit P) m := by
  induction n generalizing m k with
  | zero => cases ok
  | succ n ih =>
    intro h
    rw [rup] at ok
    dsimp only at ok
    obtain ⟨j,hj⟩ := Bool.and_eq_true _ _ |>.mp ok
    have c := prev.start (Nat.blt_eq.mp j)
    rw [fetch_eq] at hj
    cases v : Nat.ble k 1048575 <;> rw [v] at hj
    · change (_ && _) = true at hj
      obtain ⟨l,f⟩ := Bool.and_eq_true _ _ |>.mp hj
      exact ih f (h.propagate c l)
    exact c (h.has hj)

/-- A complete signed clause is included in the data for each row.
The check begins with every literal of this proposed clause false. -/
def rupLine (M data : ℕ → ℕ) (limit i : ℕ) :=
  rup M i limit (M i) (fetch id (data i))

variable {data : ℕ → ℕ} {limit : ℕ}

theorem rup_range (h : ForbidRange (OffLit P) M 0 i)
    (ok : segment (rupLine M data limit) i n = true) :
    ForbidRange (OffLit P) M 0 (i+n) := by
  intro j lo hi
  rw [Nat.zero_add] at hi
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases lt : j < i
    · exact h.start lt
    have step := segment_at ok (by omega) hi
    apply rup_sound (M := M) (k := fetch id (data j)) (i := j) (n := limit) _ step
    intro a ha b
    exact ih a (by omega) ha (by omega)

#print axioms OffLit.pos
#print axioms OffLit.neg
#print axioms OffLit.other
#print axioms AllOn.has
#print axioms AllOn.propagate
#print axioms fetch_eq
#print axioms rup_sound
#print axioms rup_range

end Kourovka.«20.12»
