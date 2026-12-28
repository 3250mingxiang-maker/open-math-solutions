/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import first_gap

/-!
# Kourovka 20.12. Two pairs with a common right shift in the remaining suffixes
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

structure Aligned (x y u v : G) (C : Finset G) : Prop where
  mixed : MixedRows x y u C
  size : #C = 5
  starts : ∀ a ∈ ({1,v} : Finset G), a ∈ C
  ends : ∀ a ∈ ({1,v} : Finset G), y⁻¹*x*a ∈ C
  apart : ∀ a ∈ ({1,v} : Finset G), ∀ b ∈ ({1,v} : Finset G), a ≠ y⁻¹*x*b
  rev : Marking C⁻¹ ({1,x,y} : Finset G)⁻¹ ({1,x⁻¹,u,u*y⁻¹} : Finset G)⁻¹ x⁻¹ (x*v)⁻¹
  thin : ThinTable C⁻¹ ({1,x,y} : Finset G)⁻¹ x⁻¹ (x*v)⁻¹
  dir : Directions x y

theorem aligned_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Aligned x y u v {1,y⁻¹*x,v,y⁻¹*x*v,w} := by
  have d : MixedRows x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} := ⟨h2,g.bad,g.middle,by simp⟩
  obtain ⟨_,_,sep,_⟩ := pair_sizes_85 g.cols
  refine ⟨d,g.cols,?_,?_,?_,g.right,d.thin g.cols g.left g.right,directions_85 h2 g⟩
  · simp
  · simp
  intro a ha b hb e
  apply disjoint_left.mp sep ha
  rw [e]
  rcases mem_insert.mp hb with rfl|h
  · simp
  simp [mem_singleton.mp h]

theorem Aligned.y_extra (d : Aligned x y u v C) (ha : a ∈ ({1,v} : Finset G)) :
    y*a ≠ x ∧ y*a ≠ x*v := by
  have e (b : G) (hb : b ∈ ({1,v} : Finset G)) : y*a ≠ x*b := fun h =>
    d.apart _ ha _ hb (by rw [mul_assoc,← h,inv_mul_cancel_left])
  exact ⟨by simpa using e 1 (by simp),e v (by simp)⟩

theorem Aligned.x_extra (d : Aligned x y u v C) (ha : a ∈ ({1,v} : Finset G)) :
    x*(y⁻¹*x*a) ≠ x ∧ x*(y⁻¹*x*a) ≠ x*v := by
  have e (b : G) (hb : b ∈ ({1,v} : Finset G)) : x*(y⁻¹*x*a) ≠ x*b :=
    fun h => d.apart _ hb _ ha (mul_left_cancel h.symm)
  exact ⟨by simpa using e 1 (by simp),e v (by simp)⟩

theorem Aligned.base_inputs (d : Aligned x y u v C) (ha : a ∈ ({1,v} : Finset G)) :
    a ∈ mixedInputs x y u C ∧ y⁻¹*x*a ∈ mixedInputs x y u C :=
  ⟨d.mixed.anchors (d.starts a ha),d.mixed.anchors (d.ends a ha)⟩

theorem Aligned.y_input (d : Aligned x y u v C) (ha : a ∈ ({1,v} : Finset G))
    (out : y*a ∉ mixedInputs x y u C) : y*a ∈ tiedEnds x y u C := by
  by_contra h
  exact out (mem_sdiff.mpr ⟨mul_mem_mul (by simp) (d.starts a ha),h⟩)

theorem Aligned.x_input (d : Aligned x y u v C) (ha : a ∈ ({1,v} : Finset G))
    (out : x*(y⁻¹*x*a) ∉ mixedInputs x y u C) : x*(y⁻¹*x*a) ∈ tiedEnds x y u C := by
  by_contra h
  exact out (mem_sdiff.mpr ⟨mul_mem_mul (by simp) (d.ends a ha),h⟩)

#print axioms aligned_85
#print axioms Aligned.y_extra
#print axioms Aligned.x_extra
#print axioms Aligned.base_inputs
#print axioms Aligned.y_input
#print axioms Aligned.x_input

end Kourovka.«20.12»
