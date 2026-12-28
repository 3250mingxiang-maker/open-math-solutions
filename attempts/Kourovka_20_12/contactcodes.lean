/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import maskwords

/-!
# Kourovka 20.12. Certifying each candidate equality for a single output
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w V : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i : ℕ}
variable {C T : List Alphabet} {A B : Finset Alphabet} {u v p q : Alphabet} {s : List ℕ}

def contactWord (w V : ℕ → Alphabet) (t : ℕ → ℕ) (i : ℕ) :=
  w i * (if t i = 3 then 1 else V (t i))⁻¹

theorem contactWord_iff :
    f (contactWord w V t i) = 1 ↔ Contact f (fun j => f (V j)) w t i := by
  rw [contactWord,map_mul,map_inv,mul_inv_eq_one,Contact]
  split <;> simp

def sameTest (u v : Alphabet) (k : ℕ) : Bool :=
  decide (turnRel u (k%128) = turnRel v (k/128%128))

theorem sameTest_imp (e : sameTest u v k = true) (h : f u = 1) : f v = 1 := by
  have a := (turnRel_eval _ (k%128)).mpr h
  rw [of_decide_eq_true e,turnRel_eval] at a
  exact a

def obviousTest (u : Alphabet) (k : ℕ) : Bool :=
  decide (turnRel u (k%128) = testShift (banned (k/8192%1048576)) (k/128%64))

theorem obviousTest_imp (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy))
    (e : obviousTest u k = true) : f u ≠ 1 := by
  intro h
  have a := (turnRel_eval _ (k%128)).mpr h
  rw [of_decide_eq_true e, testShift_eval] at a
  exact banned_ne h2 dir _ a

def columnCode (C : List Alphabet) (k : ℕ) : Alphabet := C[k%8]?.getD 1

def columnTest (u : Alphabet) (C : List Alphabet) (k : ℕ) : Bool :=
  let a := columnCode C k
  let b := columnCode C (k/8)
  decide (a ∈ C ∧ b ∈ C ∧ a ≠ b) && sameTest u (a*b⁻¹) (k/64)

theorem columnTest_imp (inj : Set.InjOn f C.toFinset)
    (e : columnTest u C k = true) : f u ≠ 1 := by
  intro h
  simp only [columnTest,Bool.and_eq_true,decide_eq_true_eq] at e
  have a := sameTest_imp e.2 h
  rw [map_mul,map_inv,mul_inv_eq_one] at a
  exact e.1.2.2 (inj (List.mem_toFinset.mpr e.1.1) (List.mem_toFinset.mpr e.1.2.1) a)

/-- The tests allow an identical free word, a forbidden relation, a
collision of columns, or an explicitly listed contact, respectively. -/
def compareOne (w V : ℕ → Alphabet) (t : ℕ → ℕ) (C : List Alphabet)
    (s : List ℕ) (p q : Alphabet) (k : ℕ) : Bool :=
  let x := k/4
  let u := p*q⁻¹
  if k%4 = 0 then decide (p = q) else
  if k%4 = 1 then obviousTest u x else
  if k%4 = 2 then columnTest u C x else
  decide (x%256 ∈ s) && sameTest u (contactWord w V t (x%256)) (x/256)

theorem compareOne_imp (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy))
    (inj : Set.InjOn f C.toFinset) (e : compareOne w V t C s p q k = true) (h : f p = f q) :
    p = q ∨ AnyOn (Contact f (fun j => f (V j)) w t) s := by
  have a : f (p*q⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
  unfold compareOne at e
  dsimp only at e
  split at e
  · exact .inl (of_decide_eq_true e)
  split at e
  · exact (obviousTest_imp h2 dir e a).elim
  split at e
  · exact (columnTest_imp inj e a).elim
  rw [Bool.and_eq_true,decide_eq_true_eq] at e
  exact .inr ⟨_,e.1,contactWord_iff.mp (sameTest_imp e.2 a)⟩

#print axioms contactWord_iff
#print axioms sameTest_imp
#print axioms obviousTest_imp
#print axioms columnTest_imp
#print axioms compareOne_imp

end Kourovka.«20.12»
