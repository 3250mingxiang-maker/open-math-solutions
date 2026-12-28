/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PrimeFibre
public import RowSums
public import OrdinaryBand
public import KernelBand

/-!
# The inequality for a fixed vector of row counts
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

def Charged (p : ℕ) (U : Finset Q) (a : ℕ) (b t : Q → ℕ) : Prop :=
  ∀ r : Q → ℕ, (∀ q ∈ U, r q ≤ b q) →
    (∑ q ∈ U, r q • q) = ∑ q ∈ U, t q • q →
      a*(a+1)/2 + (∑ q ∈ U, r q*(b q-r q)) +
        (if ∀ q ∈ U, r q = t q then 1 else 2) ≤ p

omit [DecidableEq G] in
theorem row_lifts (data : ProjectionData π j) (x : G) (eq : π x = q) :
    Lifts j x (row π A q) :=
  fun _ hz => shifted data (eq.trans (mem_filter.mp hz).2.symm)

theorem row_count (data : ProjectionData π j) (h2 : (2 : ZMod p) ≠ 0)
    (sole : Sole A R) (zero : row π A 0 ∩ R = ∅)
    (cover : collect π A (insert 0 U) = A) (no : 0 ∉ U) :
    Charged p U (row π A 0).card (fun q => (row π A q).card)
      (fun q => (row π A q ∩ R).card) := by
  classical
  intro r inside totals
  choose g hg using data.onto
  let cost := fun q => r q * ((row π A q).card-r q)
  let flag := fun q => r q = (row π A q ∩ R).card
  obtain ⟨rest⟩ := sum_bands (U := U) (π := π) data.inj sole
    (fun q => r q • g q) cost flag
    (fun q hq => ordinary_band data.inj (row_lifts data _ (hg q))
      (sole.subset row_sub) _ (inside q hq))
  obtain ⟨first⟩ := kernel_band data.inj (row_lifts data _ (map_zero π))
    (sole.subset row_sub) zero h2
  have union : row π A 0 ∪ collect π A U = A := by rw [← collected,cover]
  have s : Sole (row π A 0 ∪ collect π A U) R := by rwa [union]
  obtain ⟨both⟩ := band_union data.inj (separated no) s first rest
  rw [zero_add,union] at both
  have eq : π (∑ q ∈ U, r q • g q) = π (∑ z ∈ A ∩ R, z) := by
    have h := project_chosen π A R (insert 0 U)
    rw [cover,sum_insert no,smul_zero,zero_add] at h
    simp only [map_sum,map_nsmul,hg]
    rw [totals,← h,map_sum]
  have le := terminal both sole (shifted data eq)
  simpa only [cost,flag,true_and] using le

#print axioms row_lifts
#print axioms row_count

end Arxiv.«2612.03591».Fibres
