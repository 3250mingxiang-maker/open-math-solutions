/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import LiftWords

/-!
# Counting lifts of projected words

In a projection, letters in T have two preimages differing by a
common element of infinite order. Using i such letters guarantees
at least i+1 lifts. This gives the full sum over i in the word bound,
including both endpoints.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Lift

open Finset
open scoped Pointwise

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
  [DecidableEq G] [DecidableEq Q] {E : Finset G} {P T : Finset Q}

theorem lift_sum (π : G →+ Q) (pre : ∀ y ∈ P, ∃ x ∈ E, π x = y) (j : ℕ) :
    ∀ y ∈ j • P, ∃ x ∈ j • E, π x = y := by
  induction j with
  | zero =>
    intro y hy
    have : y = 0 := by simpa using hy
    exact ⟨0,by simp,by rw [this,map_zero]⟩
  | succ j ih =>
    intro y hy
    rw [succ_nsmul,mem_add] at hy
    obtain ⟨z,hz,w,hw,rfl⟩ := hy
    obtain ⟨a,ha,rfl⟩ := ih _ hz
    obtain ⟨b,hb,rfl⟩ := pre _ hw
    rw [succ_nsmul]
    exact ⟨a+b,add_mem_add ha hb,map_add _ _ _⟩

theorem switched_lifts (π : G →+ Q) (d : G)
    (pre : ∀ y ∈ P, ∃ x ∈ E, π x = y)
    (twice : ∀ y ∈ T, ∃ x ∈ E, π x = y ∧ x+d ∈ E)
    (j i : ℕ) {y : Q} (hy : y ∈ j • P + i • T) :
    ∃ x, π x = y ∧ ∀ l : ℕ, l ≤ i → x + l • d ∈ (j+i) • E := by
  induction i generalizing y with
  | zero =>
    rw [zero_smul, add_zero] at hy
    obtain ⟨x,hx,rfl⟩ := lift_sum π pre j y hy
    refine ⟨x,rfl,fun l hl => ?_⟩
    simpa [show l = 0 by omega] using hx
  | succ i ih =>
    rw [succ_nsmul,← add_assoc,mem_add] at hy
    obtain ⟨u,hu,w,hw,rfl⟩ := hy
    obtain ⟨x,rfl,hx⟩ := ih hu
    obtain ⟨z,hz,rfl,hz'⟩ := twice _ hw
    refine ⟨x+z,map_add _ _ _,fun l hl => ?_⟩
    rw [← Nat.add_assoc, succ_nsmul]
    cases l with
    | zero => simpa using add_mem_add (hx 0 (Nat.zero_le _)) hz
    | succ l =>
      rw [succ_nsmul,show x+z+(l • d+d)=x+l • d+(z+d) by abel]
      exact add_mem_add (hx l (by omega)) hz'

theorem count_fibre (π : G →+ Q) (d : G) (hd : Function.Injective (fun i : ℕ => i • d))
    (hz : π d = 0) (pre : ∀ y ∈ P, ∃ x ∈ E, π x = y)
    (twice : ∀ y ∈ T, ∃ x ∈ E, π x = y ∧ x+d ∈ E)
    (r : ℕ) (y : Q) :
    ((range (r+1)).filter (fun i => y ∈ (r-i) • P + i • T)).card ≤
      ((r • E).filter fun x => π x = y).card := by
  let F := (r • E).filter fun x => π x = y
  rw [← card_range F.card]
  apply card_le_card
  intro i hi
  obtain ⟨hir,hy⟩ := mem_filter.mp hi
  have hir' := mem_range.mp hir
  obtain ⟨x,rfl,hx⟩ := switched_lifts π d pre twice _ _ hy
  rw [Nat.sub_add_cancel (by omega)] at hx
  apply mem_range.mpr
  have bound : (range (i+1)).card ≤ F.card := by
    apply card_le_card_of_injOn (fun k : ℕ => x+k • d)
    · intro k hk
      exact mem_filter.mpr ⟨hx _ (by have := mem_range.mp hk; omega),
        by rw [map_add,map_nsmul,hz,smul_zero,add_zero]⟩
    · exact fun _ _ _ _ h => hd (add_left_cancel h)
  rw [card_range] at bound
  exact bound

theorem count_switched_words [Fintype Q] (π : G →+ Q) (d : G)
    (hd : Function.Injective (fun i : ℕ => i • d)) (hz : π d = 0)
    (pre : ∀ y ∈ P, ∃ x ∈ E, π x = y)
    (twice : ∀ y ∈ T, ∃ x ∈ E, π x = y ∧ x+d ∈ E) (r : ℕ) :
    (∑ i ∈ range (r+1), ((r-i) • P + i • T).card) ≤ (r • E).card := by
  let F := fun i : ℕ => (r-i) • P + i • T
  have eq (i : ℕ) : (F i).card = ∑ y : Q, if y ∈ F i then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  change (∑ i ∈ range (r+1), (F i).card) ≤ _
  simp_rw [eq]
  rw [sum_comm,card_eq_sum_card_fiberwise (s := r • E) (t := univ)
    (f := π) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro y _
  rw [← sum_filter,← card_eq_sum_ones]
  exact count_fibre π d hd hz pre twice r y

#print axioms lift_sum
#print axioms switched_lifts
#print axioms count_fibre
#print axioms count_switched_words

end Arxiv.«2612.03591».Lift
