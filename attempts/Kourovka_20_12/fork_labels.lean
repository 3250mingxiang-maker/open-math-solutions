/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import chain_limit

/-!
# Kourovka 20.12. Suffix restrictions when a third equality uses the identity letter
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

structure Fork (x y u v : G) (C : Finset G) : Prop where
  base : Twelve x y u C
  pat : PairPattern x y 1 v C
  pre : x⁻¹ ∈ C

theorem Fork.distinct (h : Fork x y u v C) : x ≠ x*v :=
  fun e => h.pat.ne (mul_left_cancel ((mul_one x).trans e))

theorem Fork.labels (h : Fork x y u v C) :
    doubleEnds x y C = {x,x*v} ∧ otherEnds x y C = {1} := by
  have e := h.pat.labels
  rw [mul_one] at e
  have f : ({1} : Finset G) ⊆ otherEnds x y C := singleton_subset_iff.mpr
    (mem_inter.mpr ⟨h.pat.members.1,mem_union_left _ (mem_image.mpr ⟨_,h.pre,mul_inv_cancel _⟩)⟩)
  have n := h.base.three
  have p := card_le_card e
  have q := card_le_card f
  rw [card_pair h.distinct] at p
  rw [card_singleton] at q
  exact ⟨(eq_of_subset_of_card_le e (by rw [card_pair h.distinct];omega)).symm,
    (eq_of_subset_of_card_le f (by rw [card_singleton];omega)).symm⟩

theorem Fork.rows (h : Fork x y u v C)
    (r : RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C a t) :
    (t = x ∨ t = x*v) ∧ (a = 1 ∨ a = u) ∨ t = 1 ∧ a = u*y⁻¹ := by
  obtain ⟨ha,ht,k,l,m⟩ := h.base.mixed.suffix_row r
  rcases ht with e|f
  · obtain ⟨i,j⟩ := mem_inter.mp e
    rw [h.labels.1] at e
    simp only [mem_insert,mem_singleton] at e
    exact .inl ⟨e,by grind only⟩
  have hc := (mem_inter.mp f).1
  rw [h.labels.2,mem_singleton] at f
  have g := l (mem_image.mpr ⟨_,h.pre,(mul_inv_cancel x).trans f.symm⟩)
  exact .inr ⟨f,by grind only⟩

theorem MixedRows.force_tie (d : MixedRows x y u C) (hc : c ∈ C)
    (only : ∀ a s, RowSuffix {1,x⁻¹,u,u*y⁻¹} {1,x,y} C a s →
      s = t ∨ ∃ b ∈ ({1,x,y} : Finset G), b*c = s) :
    t ∈ tiedEnds x y u C := by
  let B : Finset G := {1,x,y}
  let A : Finset G := {1,x⁻¹,u,u*y⁻¹}
  have rev : ¬ Triple C⁻¹ B⁻¹ A⁻¹ := fun k => d.bad (reverse_triple k)
  have pick {p a : G} (k : (p,a) ∈ grouped C⁻¹ B⁻¹ A⁻¹) (out : avoids B⁻¹ c⁻¹ (p,a)) :
      p⁻¹ = t ∧ RowSuffix A B C a⁻¹ t := by
    have j := from_grouped k
    have f : p⁻¹ = t := by
      rcases only _ _ j with f|⟨b,hb,e⟩
      · exact f
      exact (out _ (inv_mem_inv hb) (by rw [← mul_inv_rev,e,inv_inv])).elim
    exact ⟨f,f ▸ j⟩
  obtain ⟨⟨p,a⟩,k,⟨q,b⟩,l,ne,i,j⟩ :=
    two_avoiding d.up rev (by simp [B]) (by simp [A]) (inv_mem_inv hc)
  obtain ⟨ha,ra⟩ := pick k i
  obtain ⟨hb,rb⟩ := pick l j
  exact (d.tied_pair ra rb (fun e => ne (Prod.ext (inv_injective (ha.trans hb.symm))
    (inv_injective e)))).1

theorem Fork.tie (h : Fork x y u v C) : x*v ∈ tiedEnds x y u C := by
  apply h.base.mixed.force_tie h.pat.members.1
  intro a s r
  rcases h.rows r with ⟨e|e,_⟩|⟨e,_⟩
  · exact .inr ⟨x,by simp,(mul_one _).trans e.symm⟩
  · exact .inl e
  exact .inr ⟨1,by simp,(one_mul _).trans e.symm⟩

theorem Fork.second_tie (h : Fork x y u v C) (f : v = x⁻¹*y*x⁻¹) :
    x ∈ tiedEnds x y u C := by
  apply h.base.mixed.force_tie h.pre
  intro a s r
  rcases h.rows r with ⟨e|e,_⟩|⟨e,_⟩
  · exact .inl e
  · exact .inr ⟨y,by simp,by rw [e,f];group⟩
  exact .inr ⟨x,by simp,(mul_inv_cancel _).trans e.symm⟩

#print axioms Fork.distinct
#print axioms Fork.labels
#print axioms Fork.rows
#print axioms MixedRows.force_tie
#print axioms Fork.tie
#print axioms Fork.second_tie

end Kourovka.«20.12»
