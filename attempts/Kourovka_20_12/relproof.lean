/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import atoms

/-!
# Kourovka 20.12. Checking products of rotated relations
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {f : Alphabet →* G} {g : G}
variable {w : ℕ → Alphabet} {q : ℕ → Prop}
variable {m n k i j : ℕ} {s r : List ℕ}

/-- An out-of-range choice uses the first index. In the empty case
all selections agree, which also suffices for soundness. -/
def pickIn (s : List ℕ) (i : ℕ) := s[i]?.getD (s.headD 0)

def baseRel (w : ℕ → Alphabet) (s : List ℕ) (d : ℕ) :=
  testShift (w (pickIn s (d%4)) * (w (pickIn s (d/4%4)))⁻¹) (d/16)

def turnRel (a : Alphabet) (t : ℕ) := signWord t (testShift a (t/2))

/-- Use one difference, two, or a product of three. Each component
uses two indices from the proposed common fiber and a rotation. -/
def relProof (w : ℕ → Alphabet) (s : List ℕ) (d : ℕ) : Alphabet :=
  if d = 0 then baseRel w s 4 else
  let e := d-1
  let v := baseRel w s (e%1024) * baseRel w s (e/1024%1024)
  let rest := e/1048576
  if rest = 0 then v else turnRel v ((rest-1)%128) * baseRel w s ((rest-1)/128)

def certHit (w : ℕ → Alphabet) (s : List ℕ) (k : ℕ) : Bool :=
  decide (turnRel (relProof w s (k/8589934592)) (k%128) =
    testShift (banned (k/8192%1048576)) (k/128%64))

omit [DecidableEq G] in
theorem pickIn_same (h : Together (fun i => f (w i) = g) s) (i j : ℕ) :
    f (w (pickIn s i)) = f (w (pickIn s j)) := by
  cases s with
  | nil => simp [pickIn]
  | cons a t =>
    have mem (k : ℕ) : pickIn (a::t) k ∈ a :: t := by
      unfold pickIn
      cases e : (a::t)[k]? with
      | none => simp
      | some v => exact List.mem_of_getElem? e
    exact (h _ (mem i)).trans (h _ (mem j)).symm

omit [DecidableEq G] in
theorem testShift_eval (a : Alphabet) (i : ℕ) : f (testShift a i) = 1 ↔ f a = 1 := by
  unfold testShift
  simp only [map_mul,map_inv]
  rw [mul_assoc,inv_mul_eq_one,eq_comm,mul_eq_right]

omit [DecidableEq G] in
theorem turnRel_eval (a : Alphabet) (i : ℕ) : f (turnRel a i) = 1 ↔ f a = 1 := by
  unfold turnRel signWord
  split
  · exact testShift_eval _ _
  rw [map_inv,inv_eq_one,testShift_eval]

omit [DecidableEq G] in
theorem relProof_eval (h : Together (fun i => f (w i) = g) s) (d : ℕ) :
    f (relProof w s d) = 1 := by
  have e (t : ℕ) : f (baseRel w s t) = 1 := by
    rw [baseRel,testShift_eval,map_mul,map_inv,mul_inv_eq_one]
    exact pickIn_same h _ _
  unfold relProof
  split
  · exact e _
  dsimp only
  split
  · rw [map_mul,e,e,one_mul]
  rw [map_mul,e,mul_one,turnRel_eval,map_mul,e,e,one_mul]

omit [DecidableEq G] in
theorem certHit_sound (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (hit : certHit w s k = true) : ¬ Together (fun i => f (w i) = g) s := by
  intro h
  have e := (turnRel_eval (f := f) _ (k%128)).mpr (relProof_eval h (k/8589934592))
  rw [of_decide_eq_true hit,testShift_eval] at e
  exact banned_ne h2 d _ e

def verifyCaps (w : ℕ → Alphabet) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | s::t, k::u => certHit w s k && verifyCaps w t u
  | _, _ => false

omit [DecidableEq G] in
theorem verifyCaps_sound {E : List (List ℕ)} {codes : List ℕ}
    (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (v : verifyCaps w E codes = true) :
    Rejects (fun i => f (w i) = g) E := by
  induction E generalizing codes with
  | nil => simp [Rejects]
  | cons a E ih =>
    cases codes with
    | nil => simp [verifyCaps] at v
    | cons k u =>
      rw [verifyCaps,Bool.and_eq_true] at v
      intro s h
      rcases List.mem_cons.mp h with e|e
      · subst s;exact certHit_sound h2 d v.1
      exact ih v.2 s e

#print axioms pickIn_same
#print axioms testShift_eval
#print axioms turnRel_eval
#print axioms relProof_eval
#print axioms certHit_sound
#print axioms verifyCaps_sound

end Kourovka.«20.12»
