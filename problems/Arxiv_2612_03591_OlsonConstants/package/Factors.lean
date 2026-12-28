/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Radix
public import Traverse

/-!
# Testing all groups at a specified order

The cardinality parameter in the check is an excluded size. Enumerating
the prime powers uses the structure theorem, not an input list of groups.
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust

open Finset

def decompositions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,n => if n = 1 then [[]] else []
  | l+1,b,n => if n = 1 then [[]] else
      (List.range (n+1)).flatMap fun d =>
        if b ≤ d ∧ d ∣ n ∧ IsPrimePow d then
          (decompositions l d (n/d)).map (d :: ·)
        else []

def types (n : ℕ) : List (List ℕ) := decompositions n 2 n

theorem divisor_count {f : List ℕ} (pf : ∀ a ∈ f, IsPrimePow a) : f.length+1 ≤ f.prod := by
  induction f with
  | nil => simp
  | cons a f ih =>
    have h := (pf a (by simp)).two_le
    have h₁ := ih (fun b hb => pf b (List.mem_cons_of_mem _ hb))
    rw [List.length_cons,List.prod_cons]
    nlinarith [Nat.mul_le_mul h h₁]

theorem get_decomposition {f : List ℕ} (pf : ∀ a ∈ f, IsPrimePow a)
    (ordered : f.Pairwise (· ≤ ·)) {l b : ℕ} (le : f.length ≤ l) (lo : ∀ a ∈ f, b ≤ a) :
    f ∈ decompositions l b f.prod := by
  induction f generalizing l b with
  | nil => cases l <;> simp [decompositions]
  | cons d f ih =>
    have hp := pf d (by simp)
    have pf' : ∀ a ∈ f, IsPrimePow a := fun a ha => pf a (List.mem_cons_of_mem _ ha)
    have hl := hp.two_le
    have hf := divisor_count pf'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rw [List.length_cons] at le;omega : l ≠ 0)
    have h : d ≤ d*f.prod := by nlinarith
    have hd : 0 < d := by omega
    rw [List.prod_cons,decompositions,ite_eq_right (by omega : d*f.prod ≠ 1)]
    apply List.mem_flatMap.mpr
    refine ⟨d,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left (show b ≤ d ∧ d ∣ d*f.prod ∧ IsPrimePow d from
      ⟨lo d (by simp),dvd_mul_right _ _,hp⟩),Nat.mul_div_cancel_left _ hd]
    have ⟨lower,ord⟩ := List.pairwise_cons.mp ordered
    exact List.mem_map.mpr ⟨f,ih pf' ord (by simpa using le) lower,rfl⟩

theorem find_labels (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ f ∈ types (Fintype.card G), Nonempty (Labels f G) := by
  obtain ⟨f,h,ord,pf,good⟩ := label_group G
  refine ⟨f,?_,good⟩
  rw [← h]
  exact get_decomposition pf ord (by have := divisor_count pf; omega)
    (fun a ha => (pf a ha).two_le)

def testOrder (n k : ℕ) := (types n).all fun f => passes f k

theorem check_order {G : Type*} [AddCommGroup G] [Fintype G] {n k : ℕ}
    (order : Fintype.card G = n) (checked : testOrder n k = true)
    (A : Finset G) (size : A.card = k) : ¬IsZeroSumFree A := by
  classical
  obtain ⟨f,h,⟨lab⟩⟩ := find_labels G
  rw [order] at h
  exact verified lab (List.all_eq_true.mp checked f h) A size

#print axioms divisor_count
#print axioms get_decomposition
#print axioms find_labels
#print axioms check_order

end Arxiv.«2612.03591».Exhaust
