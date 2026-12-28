/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import joint_peaks
public import shift_layers
public import row_tests

/-!
# Kourovka 20.12. Products of two blocks normalized in one direction
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}
variable {H : Subgroup G} {F W X Y Z : Finset G} {M : Finset (G × G)} {e f : G × G}


variable {J : Subgroup G}

theorem block_absorption (h2 : HasUniqueNProd 2 G) (h : SupportsShifts H)
    (j : SupportsShifts J) (norm : ActsInside J H)
    (left : ∀ t ∈ T, t ∈ J) (right : ∀ a ∈ A, ∀ b ∈ A, a*b⁻¹ ∈ H)
    (B : Finset G) :
    ∃ X : Finset G, X.Nonempty ∧ Absorbs X (T*A*B) (fun p => ¬ Multiple (T*A) B p) := by
  obtain ⟨X,hx,cover⟩ := joint_peaks h2 h j norm (T*A*B)
  refine ⟨X,hx,?_⟩
  intro x mx p mp
  obtain ⟨w,hw,q,hq,⟨l,r⟩,eq⟩ := cover x mx p mp
  exact ⟨w,hw,q,hq,joint_product norm left right l r,eq⟩

theorem block_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty)
    (prod : P 0 = T*A) (s : SupportsShifts H) (j : SupportsShifts J)
    (norm : ActsInside J H) (left : ∀ t ∈ T, t ∈ J)
    (right : ∀ a ∈ A, ∀ b ∈ A, a*b⁻¹ ∈ H) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  obtain ⟨X,hx,cover⟩ := block_absorption h2 s j norm left right (P (Fin.succ 0))
  exact absorbed_front h P ne hx (by rwa [prod])

omit [DecidableEq G] in
theorem powers_abelian (x : G) : AbelianInside (Subgroup.zpowers x) := by
  intro a ha b hb
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  rw [← zpow_add,← zpow_add,add_comm]

theorem rectangular_front (h2 : HasUniqueNProd 2 G) (h : HasUniqueNProd (n+1) G)
    (P : Fin (n+2) → Finset G) (ne : ∀ i, (P i).Nonempty) (prod : P 0 = {1,y}*{1,x})
    (norm : ActsInside (Subgroup.zpowers y) (Subgroup.zpowers x)) :
    ∃ g, ∃! a, (∀ i, a i ∈ P i) ∧ (List.ofFn a).prod = g := by
  have sub (a t : G) (ht : t ∈ ({1,a} : Finset G)) : t ∈ Subgroup.zpowers a := by
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact Subgroup.one_mem _
    exact Subgroup.mem_zpowers _
  exact block_front h2 h P ne prod (powers_abelian x).shifts (powers_abelian y).shifts norm
    (sub y) (fun a ha b hb => Subgroup.mul_mem _ (sub x a ha)
      (Subgroup.inv_mem _ (sub x b hb)))

#print axioms block_absorption
#print axioms block_front
#print axioms powers_abelian
#print axioms rectangular_front

end Kourovka.«20.12»
