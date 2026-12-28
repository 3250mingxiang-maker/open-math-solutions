/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import contactcodes

/-!
# Kourovka 20.12. From a free singleton to a clause of contacts
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] {f : Alphabet →* G}
variable {w V : ℕ → Alphabet} {t : ℕ → ℕ} {k m n i : ℕ}
variable {C T : List Alphabet} {A B : Finset Alphabet} {u v p q : Alphabet} {s : List ℕ}

def compareRow (w V : ℕ → Alphabet) (t : ℕ → ℕ) (C : List Alphabet)
    (s : List ℕ) (p : Alphabet) : List Alphabet → ℕ → Bool
  | [], _ => true
  | q :: qs, k =>
    compareOne w V t C s p q (k%34359738368) &&
    compareRow w V t C s p qs (k/34359738368)

theorem compareRow_imp (h2 : HasUniqueNProd 2 G) (dir : Directions (f wx) (f wy))
    (inj : Set.InjOn f C.toFinset) (e : compareRow w V t C s p T k = true)
    (hq : q ∈ T) (h : f p = f q) : p = q ∨ AnyOn (Contact f (fun j => f (V j)) w t) s := by
  induction T generalizing k with
  | nil => simp at hq
  | cons a l ih =>
    rw [compareRow,Bool.and_eq_true] at e
    rcases List.mem_cons.mp hq with rfl|b
    · exact compareOne_imp h2 dir inj e.1 h
    exact ih e.2 b

/-- One covering clause. The comparison codes use 35 bits each. -/
def Probe (w V : ℕ → Alphabet) (t : ℕ → ℕ) (A B : Finset Alphabet) (C T : List Alphabet)
    (s : List ℕ) (p : Alphabet) (k : ℕ) : Prop :=
  SingleAt A B C.toFinset p ∧ compareRow w V t C s p T k = true

instance (w V : ℕ → Alphabet) (t : ℕ → ℕ) (A B : Finset Alphabet) (C T : List Alphabet)
    (s : List ℕ) (p : Alphabet) (k : ℕ) : Decidable (Probe w V t A B C T s p k) := by
  unfold Probe SingleAt
  infer_instance

theorem Probe.forces [DecidableEq G] {a : G}
    (h : Probe w V t A B C T s p k) (h2 : HasUniqueNProd 2 G)
    (dir : Directions (f wx) (f wy)) (inj : Set.InjOn f C.toFinset)
    (sub : A*B*C.toFinset ⊆ T.toFinset)
    (bad : ¬ Triple (A.image f) (B.image f) (band (C.toFinset.image f) a)) :
    AnyOn (Contact f (fun j => f (V j)) w t) s := by
  by_contra none
  obtain ⟨x,hx,y,hy,c,hc,rfl,one⟩ := h.1
  apply bad
  refine ⟨_,mem_image_of_mem f hx,_,mem_image_of_mem f hy,_,mem_band.mpr
    ⟨_,mem_image_of_mem f hc,rfl⟩,?_⟩
  intro i hi' j hj' l hl' e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hj'
  obtain ⟨z,hz,rfl⟩ := mem_band.mp hl'
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  rw [← mul_assoc (f i*f j),← mul_assoc (f x*f y)] at e
  have eq : f (i*j*l) = f (x*y*c) := by simpa only [map_mul] using mul_right_cancel e
  have hl' := List.mem_toFinset.mp (sub (mul_mem_mul (mul_mem_mul hi hj) hl))
  have r := (compareRow_imp h2 dir inj h.2 hl' eq.symm).resolve_right none
  obtain ⟨rfl,rfl,rfl⟩ := one _ hi _ hj _ hl r.symm
  exact ⟨rfl,rfl,rfl⟩

#print axioms compareRow_imp
#print axioms Probe.forces

end Kourovka.«20.12»
