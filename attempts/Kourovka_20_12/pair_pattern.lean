/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import triangle_bound

/-!
# Kourovka 20.12. The two disjoint pairs have suffix labels outside the columns
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- Two disjoint paired starts and ends, with the corresponding suffixes off C. -/
structure PairPattern (x y a b : G) (C : Finset G) : Prop where
  ne : a ≠ b
  starts : ∀ s ∈ ({a,b} : Finset G), s ∈ C
  ends : ∀ s ∈ ({a,b} : Finset G), y⁻¹*x*s ∈ C
  apart : ∀ s ∈ ({a,b} : Finset G), ∀ t ∈ ({a,b} : Finset G), s ≠ y⁻¹*x*t
  off : ∀ s ∈ ({a,b} : Finset G), x*s ∉ C

theorem MixedRows.no_full (d : MixedRows x y u C)
    (h : Active C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹ t⁻¹)
    (m : t ∈ doubleEnds x y C) : t ∉ C := by
  intro e
  obtain ⟨ht,a,ha,k⟩ := h
  have r := from_grouped (mem_grouped.mpr ⟨ht,ha,k⟩)
  rw [inv_inv] at r
  obtain ⟨row,_,c,p,q⟩ := d.suffix_row r
  have k := c e
  have l := p (mem_inter.mp m).1
  have j := q (mem_inter.mp m).2
  grind only

theorem Aligned.pattern (d : Aligned x y u v C) : PairPattern x y 1 v C := by
  have n : (1 : G) ≠ v := by
    intro e
    exact d.rev.ne (by rw [← e,mul_one])
  refine ⟨n,d.starts,d.ends,d.apart,?_⟩
  intro s hs
  apply d.mixed.no_full _ (double_hit (d.starts s hs) (d.ends s hs))
  rcases mem_insert.mp hs with e|e
  · rw [e,mul_one];exact d.rev.first
  rw [mem_singleton.mp e];exact d.rev.second

theorem PairPattern.list (d : PairPattern x y a b C) (size : #C = 5) :
    ∃ w, C = {a,y⁻¹*x*a,b,y⁻¹*x*b,w} := by
  let S : Finset G := {a,b}
  let V := S.image (y⁻¹*x*·)
  have sep : Disjoint S V := by
    apply disjoint_left.mpr
    intro s hs hv
    obtain ⟨t,ht,e⟩ := mem_image.mp hv
    exact d.apart s hs t ht e.symm
  have n : #S = 2 := card_pair d.ne
  have m : #V = 2 := (card_image_of_injective _ (fun _ _ => mul_left_cancel)).trans n
  have sub : S ∪ V ⊆ C := by
    apply union_subset (fun s hs => d.starts s hs)
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact d.ends s hs
  have t : #(C \ (S ∪ V)) = 1 := by
    rw [card_sdiff_of_subset sub,card_union_of_disjoint sep,size,n,m]
  obtain ⟨w,e⟩ := card_eq_one.mp t
  have q := sdiff_union_of_subset sub
  rw [e] at q
  refine ⟨w,q.symm.trans ?_⟩
  ext p
  simp only [V,S,image_insert,image_singleton,mem_union,mem_insert,mem_singleton]
  tauto

theorem PairPattern.paired (d : PairPattern x y a b C) (size : #C = 5) :
    PairedEnds x y C := by
  obtain ⟨w,e⟩ := d.list size
  refine ⟨w,fun c hc => ?_⟩
  have hit (s : G) (hs : s ∈ ({a,b} : Finset G)) (f : c = s ∨ c = y⁻¹*x*s) :
      ∃ i ∈ C, ∃ j ∈ C, x*i = y*j ∧ (c = i ∨ c = j) :=
    ⟨s,d.starts s hs,_,d.ends s hs,by group,f⟩
  rw [e] at hc
  simp only [mem_insert,mem_singleton] at hc
  rcases hc with f|f|f|f|f
  · exact .inr (hit a (by simp) (.inl f))
  · exact .inr (hit a (by simp) (.inr f))
  · exact .inr (hit b (by simp) (.inl f))
  · exact .inr (hit b (by simp) (.inr f))
  exact .inl f

#print axioms MixedRows.no_full
#print axioms Aligned.pattern
#print axioms PairPattern.list
#print axioms PairPattern.paired

end Kourovka.«20.12»
