/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import conditional_bins
public import contactcodes

/-!
# Kourovka 20.12. Counting extra equalities within a block by a residual list of relators
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w V : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i : ℕ}
variable {C T : List Alphabet} {A B : Finset Alphabet} {u v p q : Alphabet} {s : List ℕ}

def innerWords : List Alphabet → List Alphabet
  | [] => []
  | a::S => S.map (fun b => a*b⁻¹) ++ innerWords S

def residual : List Alphabet → List ℕ → Multiset Alphabet
  | X, [] => X
  | [], _ => 0
  | a::S, k::t => if obviousTest a k then residual S t else {a} + residual S t

variable [DecidableEq G]

theorem hits_one (f : Alphabet →* G) (p : Alphabet) :
    hits f 1 {p} = if f p = 1 then 1 else 0 := by
  simpa using hits_replicate f 1 p 1

theorem internal_loss (f : Alphabet →* G) (T : List Alphabet) :
    T.length ≤ #(T.toFinset.image f) + hits f 1 (innerWords T) := by
  induction T with
  | nil => simp
  | cons a T ih =>
    let W := T.map (fun b => a*b⁻¹)
    have x : (↑(innerWords (a :: T)) : Multiset Alphabet) = (↑W : Multiset Alphabet) +
        (↑(innerWords T) : Multiset Alphabet) := rfl
    rw [List.length_cons,List.toFinset_cons,image_insert,x,hits_add]
    by_cases h : f a ∈ T.toFinset.image f
    · rw [insert_eq_of_mem h]
      obtain ⟨b,hb,e⟩ := mem_image.mp h
      have h : 0 < hits f 1 W := by
        apply Multiset.countP_pos.mpr
        refine ⟨a*b⁻¹,Multiset.mem_coe.mpr
          (List.mem_map.mpr ⟨b,List.mem_toFinset.mp hb,rfl⟩),?_⟩
        rw [map_mul,map_inv,e,mul_inv_cancel]
      omega
    rw [card_insert_of_notMem h]
    omega

theorem residual_exact (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy))
    (T : List Alphabet) (s : List ℕ) : hits f 1 (residual T s) = hits f 1 T := by
  induction T generalizing s with
  | nil => cases s <;> rfl
  | cons a T ih =>
    cases s with
    | nil => rfl
    | cons k t =>
      have x : (↑(a :: T) : Multiset Alphabet) = {a} + (↑T : Multiset Alphabet) := rfl
      rw [residual,x,hits_add]
      split
      next h =>
        rw [hits_one,ite_eq_right (obviousTest_imp h2 d h),zero_add,ih]
      rw [hits_add,ih]

def LossCheck (S : Finset Alphabet) (m : ℕ) (M : Multiset Alphabet) (T : List Alphabet)
    (s : List ℕ) : Prop := S = T.toFinset ∧ T.length = m ∧ residual (innerWords T) s = M

instance (S : Finset Alphabet) (m : ℕ) (M : Multiset Alphabet) (T : List Alphabet)
    (s : List ℕ) : Decidable (LossCheck S m M T s) := by
  unfold LossCheck
  infer_instance

theorem LossCheck.lower {M : Multiset Alphabet} (h : LossCheck A m M T s)
    (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy)) :
    m ≤ #(A.image f) + hits f 1 M := by
  rw [h.1,← h.2.1,← h.2.2,residual_exact h2 d]
  exact internal_loss f T

#print axioms hits_one
#print axioms internal_loss
#print axioms residual_exact
#print axioms LossCheck.lower

end Kourovka.«20.12»
