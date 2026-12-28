/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import OrientRows

/-!
# Partitions of the oriented subset by quotient element
-/

@[expose] public section

namespace Arxiv.«2612.03591».Fibres

open Finset Support Bounds Grid

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] {j : ZMod p →+ G} {x y : G}
  {A B R : Finset G} {d e : ℕ} {α β : Prop}

set_option maxHeartbeats 800000

variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q] {π : G →+ Q}
  {U : Finset Q} {q : Q}

def row (π : G →+ Q) (A : Finset G) (q : Q) := A.filter (fun z => π z = q)

def collect (π : G →+ Q) (A : Finset G) (U : Finset Q) :=
  A.filter (fun z => π z ∈ U)

omit [DecidableEq G] in
theorem collect_zero : collect π A ∅ = ∅ := by simp [collect]

omit [DecidableEq G] in
theorem collect_sub : collect π A U ⊆ A := filter_subset _ _

omit [DecidableEq G] in
theorem row_sub : row π A q ⊆ A := filter_subset _ _

theorem collected (π : G →+ Q) (A : Finset G) (q : Q) (U : Finset Q) :
    collect π A (insert q U) = row π A q ∪ collect π A U := by
  ext z
  simp only [row,collect,mem_filter,mem_insert,mem_union]
  tauto

omit [DecidableEq G] in
theorem separated (hq : q ∉ U) :
    Disjoint (row π A q) (collect π A U) := by
  exact disjoint_left.mpr fun z s t =>
    hq ((mem_filter.mp s).2 ▸ (mem_filter.mp t).2)

omit [DecidableEq G] in
theorem collect_all (h : ∀ z ∈ A, π z ∈ U) : collect π A U = A :=
  filter_true_of_mem h

theorem collect_size (π : G →+ Q) (A : Finset G) (U : Finset Q) :
    (collect π A U).card = ∑ q ∈ U, (row π A q).card := by
  induction U using Finset.induction_on with
  | empty => rw [collect_zero,card_empty,sum_empty]
  | @insert q U miss ih =>
    rw [collected,card_union_of_disjoint (separated miss),ih,sum_insert miss]

theorem project_chosen (π : G →+ Q) (A R : Finset G) (U : Finset Q) :
    π (∑ z ∈ collect π A U ∩ R, z) = ∑ q ∈ U, (row π A q ∩ R).card • q := by
  induction U using Finset.induction_on with
  | empty => simp [collect_zero]
  | @insert q U miss ih =>
    rw [collected,union_inter_distrib_right,
      sum_union ((separated miss).mono inter_subset_left inter_subset_left),
      map_add,ih,sum_insert miss,map_sum]
    congr 1
    exact (sum_congr rfl fun z hz => (mem_filter.mp (mem_inter.mp hz).1).2).trans
      (sum_const _)

#print axioms collect_zero
#print axioms collect_sub
#print axioms row_sub
#print axioms collected
#print axioms separated
#print axioms collect_all
#print axioms collect_size
#print axioms project_chosen

end Arxiv.«2612.03591».Fibres
