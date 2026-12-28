/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import return_letter

/-!
# Kourovka 20.12. A bounded return along a time-dependent path in a finite set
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


/-- Sites reachable backwards in at most n transitions. No identity
step is added to the set of allowed transitions. -/
noncomputable def pathSites (B S : Finset G) (x : G) (n : ℕ) : Finset G := by
  classical
  exact B.filter (fun q => ∃ k ≤ n, ∃ s ∈ S^k, s*q = x)

theorem mem_pathSites : q ∈ pathSites B S x n ↔
    q ∈ B ∧ ∃ k ≤ n, ∃ s ∈ S^k, s*q = x := by
  classical
  exact mem_filter

theorem pathSites_start (hx : x ∈ B) (S : Finset G) (n : ℕ) :
    x ∈ pathSites B S x n :=
  mem_pathSites.mpr ⟨hx,0,Nat.zero_le _,1,by simp,one_mul _⟩

theorem pathSites_inclusion (hs : s ∈ S) (eq : s*y = x) :
    pathSites B S y n ⊆ pathSites B S x (n+1) := by
  intro z m
  obtain ⟨hz,k,hk,t,ht,e⟩ := mem_pathSites.mp m
  refine mem_pathSites.mpr ⟨hz,k+1,by omega,s*t,?_,by rw [mul_assoc,e,eq]⟩
  rw [pow_succ']
  exact mul_mem_mul hs ht

theorem pathSites_strict (hx : x ∈ B) (hs : s ∈ S) (eq : s*y = x)
    (avoid : ∀ k, 0 < k → k ≤ n+1 → (1 : G) ∉ S^k) :
    pathSites B S y n ⊂ pathSites B S x (n+1) := by
  refine ⟨pathSites_inclusion hs eq,?_⟩
  intro sub
  obtain ⟨_,k,hk,t,ht,e⟩ := mem_pathSites.mp (sub (pathSites_start hx S (n+1)))
  have r : s*t = 1 := mul_right_cancel (show s*t*x = 1*x by rw [mul_assoc,e,eq,one_mul])
  apply avoid (k+1) (by omega) (by omega)
  rw [pow_succ']
  exact mem_mul.mpr ⟨s,hs,t,ht,r⟩

theorem finite_path_return (B S : Finset G) (state : ℕ → G → Prop)
    (start : ∃ x ∈ B, state 0 x)
    (step : ∀ i < #B, ∀ x ∈ B, state i x →
      ∃ s ∈ S, ∃ y ∈ B, s*y = x ∧ state (i+1) y) :
    ∃ k, 0 < k ∧ k ≤ #B ∧ (1 : G) ∈ S^k := by
  by_contra! avoid
  have count (n i : ℕ) {x : G} (le : i+n ≤ #B) (hx : x ∈ B) (st : state i x) :
      n < #(pathSites B S x n) := by
    induction n generalizing i x with
    | zero => exact card_pos.mpr ⟨x,pathSites_start hx S 0⟩
    | succ n ih =>
      obtain ⟨s,hs,y,hy,eq,next⟩ := step i (by omega) x hx st
      have smaller := pathSites_strict (n := n) hx hs eq
        (fun k pos hk => avoid k pos (by omega))
      have bound := ih (i+1) (by omega) hy next
      exact Nat.lt_of_le_of_lt bound (card_lt_card smaller)
  obtain ⟨x,hx,st⟩ := start
  have imp := count (x := x) #B 0 (by omega) hx st
  exact (Nat.not_lt_of_ge (card_le_card (filter_subset _ _))) imp

#print axioms mem_pathSites
#print axioms pathSites_start
#print axioms pathSites_inclusion
#print axioms pathSites_strict
#print axioms finite_path_return

end Kourovka.«20.12»
