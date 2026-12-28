/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import paired_ties

/-!
# Kourovka 20.12. Only seven new inputs in the direction of the two pairs
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem Aligned.fourth_input (d : Aligned x y u v C) (large : 11 ≤ #(mixedInputs x y u C))
    (a : G) (ha : a ∈ ({1,v} : Finset G)) :
    y*a ∈ mixedInputs x y u C ∧ x*(y⁻¹*x*a) ∈ mixedInputs x y u C := by
  have m := d.mixed.input_cost
  rw [d.size] at m
  have k := d.mixed.tie_limit d.size.le d.rev (by omega)
  obtain ⟨i,j⟩ := d.y_extra ha
  obtain ⟨p,q⟩ := d.x_extra ha
  constructor
  · by_contra out
    have f := k (d.y_input ha out)
    simp [i,j] at f
  by_contra out
  have f := k (d.x_input ha out)
  simp [p,q] at f

/-- Select the common initial points for the two right translates. -/
theorem Aligned.segment (d : Aligned x y u v C) :
    ∃ K : Finset G, #(mixedInputs x y u C) ≤ #K + 7 ∧
      ∀ i ∈ K, ∀ a ∈ ({1,v} : Finset G), i*a ∈ mixedInputs x y u C := by
  let g := y⁻¹*x
  let D := mixedInputs x y u C
  let P := fun i => ∀ a ∈ ({1,v} : Finset G), i*a ∈ D
  have only := d.mixed.eleven d.size
  have count : #({1,g,y,x*g} : Finset G) = 4 := by
    rw [show x*g = x*y⁻¹*x by unfold g;group]
    exact d.dir.four_inputs d.mixed.up
  have l : #({1,g} : Finset G) ≤ 2 := card_le_two
  have sub (i j : G) : ({1,g,i,j} : Finset G) ⊆ insert j (insert i {1,g}) := by
    intro h hh
    simp only [mem_insert,mem_singleton] at hh ⊢
    tauto
  have sz (i j : G) (h : #({1,g,i,j} : Finset G) = 4) :
      3 ≤ #(insert i ({1,g} : Finset G)) ∧ 2 ≤ #({1,g} : Finset G) := by
    have a := (card_le_card (sub i j)).trans (card_insert_le _ _)
    have b := card_insert_le i ({1,g} : Finset G)
    omega
  have b := sz _ _ count
  have c := sz (x*g) y (by rwa [show ({1,g,x*g,y} : Finset G) = {1,g,y,x*g} by
    ext a;simp only [mem_insert,mem_singleton];tauto])
  have base : ∀ i ∈ ({1,g} : Finset G), P i := by
    intro i hi a ha
    rcases mem_insert.mp hi with rfl|e
    · rw [one_mul];exact (d.base_inputs ha).1
    rw [mem_singleton.mp e];exact (d.base_inputs ha).2
  have extra (i : G) (hi : P i) : ∀ t ∈ insert i ({1,g} : Finset G), P t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    · exact hi
    exact base t h
  by_cases big : 11 ≤ #D
  · refine ⟨{1,g,y,x*g},by omega,?_⟩
    intro i hi a ha
    by_cases k : i ∈ ({1,g} : Finset G)
    · exact base _ k _ ha
    obtain ⟨m,n⟩ := d.fourth_input big a ha
    have f : i = y ∨ i = x*g := by
      simp only [mem_insert,mem_singleton] at hi k
      tauto
    rcases f with rfl|e
    · exact m
    rw [e,mul_assoc x g];exact n
  by_cases fit : 10 ≤ #D
  · rcases d.third_input fit with p|p
    · exact ⟨insert y {1,g},by change #D ≤ _;omega,extra _ p⟩
    exact ⟨insert (x*g) {1,g},by change #D ≤ _;omega,extra _ (fun a ha => by
      rw [mul_assoc x g];exact p a ha)⟩
  exact ⟨{1,g},by change #D ≤ _;omega,base⟩

#print axioms Aligned.fourth_input
#print axioms Aligned.segment

end Kourovka.«20.12»
