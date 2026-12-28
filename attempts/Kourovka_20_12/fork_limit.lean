/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import fork_labels

/-!
# Kourovka 20.12. The only possible side of size eighteen and its exact unique pairs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem Fork.first_small (h : Fork x y u v C) : #(fiveGrid x y * C) ≤ 17 := by
  have sub : leftPairs x y u C ⊆ {(1,x),(1,x*v)} := by
    rintro ⟨a,t⟩ k
    obtain ⟨ha,r⟩ := mem_sidePairs.mp k
    have no := disjoint_left.mp h.base.mixed.disjoint ha
    rcases h.rows r with ⟨e,f|f⟩|⟨_,f⟩
    · rw [f];simp only [mem_insert,mem_singleton,Prod.mk.injEq,true_and]
      exact e
    · exact (no (by rw [f];simp)).elim
    exact (no (by rw [f];simp)).elim
  have m : #(leftPairs x y u C) ≤ 2 := (card_le_card sub).trans card_le_two
  obtain ⟨l,_,_,_,_,n,p⟩ := h.base.bounds
  omega

theorem Fork.four_small (h : Fork x y u v C) (f : v = x⁻¹*y*x⁻¹) :
    #(fiveGrid x y * C) ≤ 17 ∧ #(fiveGrid y x * C) ≤ 17 := by
  refine ⟨h.first_small,?_⟩
  by_contra! high
  have one := (h.base.exact_inputs high).2
  exact h.distinct (card_le_one.mp one.le _ (h.second_tie f) _ h.tie)

theorem Fork.large (h : Fork x y u v C) (high : 35 ≤ #(fiveGrid x y * C) + #(fiveGrid y x * C)) :
    #(fiveGrid x y * C) = 17 ∧ #(fiveGrid y x * C) = 18 := by
  have l := h.first_small
  have r := (h.base.extended (by omega)).1
  omega

theorem Fork.left (h : Fork x y u v C) (high : 18 ≤ #(fiveGrid y x * C)) :
    leftPairs x y u C = {(1,x*v)} := by
  have n := (h.base.extended high).2.1
  have z := mem_tied.mp h.tie
  have t : (1,x*v) ∈ leftPairs x y u C :=
    mem_sidePairs.mpr ⟨by simp,by simp,double_sub z.1,z.2.1⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr t) (by rw [card_singleton,n])).symm

theorem Fork.right (h : Fork x y u v C) (high : 18 ≤ #(fiveGrid y x * C)) :
    rightPairs x y u C = {(u,x),(u,x*v),(u*y⁻¹,1)} := by
  have n := (h.base.extended high).2.2.1
  apply eq_of_subset_of_card_le
  · rintro ⟨a,t⟩ k
    obtain ⟨ha,r⟩ := mem_sidePairs.mp k
    have no := disjoint_left.mp h.base.mixed.disjoint.symm ha
    rcases h.rows r with ⟨k',f|f⟩|⟨e,f⟩
    · exact (no (by rw [f];simp)).elim
    · rw [f]
      rcases k' with e|e <;> rw [e] <;> simp
    rw [e,f];simp
  rw [n]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)

theorem Fork.inputs (h : Fork x y u v C) (high : 18 ≤ #(fiveGrid y x * C)) :
    mixedInputs x y u C = (({1,x,y} : Finset G)*C) \ {x*v} := by
  have n := (h.base.exact_inputs high).2
  have e : ({x*v} : Finset G) = tiedEnds x y u C :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr h.tie) (by rw [n,card_singleton])
  rw [e];rfl

theorem Fork.cut (h : Fork x y u v C) (high : 18 ≤ #(fiveGrid y x * C))
    (k : t ∈ mixedInputs x y u C)
    (r : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C a t) :
    (a = u ∧ t = x) ∨ a = u*y⁻¹ ∧ t = 1 := by
  have out : t ≠ x*v := fun e => (mem_sdiff.mp k).2 (e ▸ h.tie)
  have j := r.1
  rw [MixedRows.parts] at j
  rcases mem_union.mp j with l|l
  · have p : (a,t) ∈ leftPairs x y u C := mem_sidePairs.mpr ⟨l,r⟩
    rw [h.left high,mem_singleton] at p
    exact (out (Prod.mk.inj p).2).elim
  have p : (a,t) ∈ rightPairs x y u C := mem_sidePairs.mpr ⟨l,r⟩
  rw [h.right high] at p
  simp only [mem_insert,mem_singleton,Prod.mk.injEq,out,and_false,false_or] at p
  exact p

#print axioms Fork.first_small
#print axioms Fork.four_small
#print axioms Fork.large
#print axioms Fork.left
#print axioms Fork.right
#print axioms Fork.inputs
#print axioms Fork.cut

end Kourovka.«20.12»
