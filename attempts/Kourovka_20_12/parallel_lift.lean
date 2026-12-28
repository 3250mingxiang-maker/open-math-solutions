/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import parallel_shape
public import parallel_hits

/-!
# Kourovka 20.12. Specializing the comparison checker to a translated matching
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

variable {f : Alphabet →* G} {T : List Alphabet}

omit [DecidableEq G] in
theorem parallel_map (x y v w : G) : ∃ f : Alphabet →* G,
    f wx = x ∧ f wy = y ∧ f wu = v ∧ f ww = w := by
  let s (i : ℕ) := if i = 0 then x else if i = 1 then y else if i = 2 then v else w
  exact ⟨FreeGroup.lift s,by simp [wx,s],by simp [wy,s],by simp [wu,s],by simp [ww,s]⟩

theorem parallel_image (d : TwoLayers (f wx) (f wy) (f wy*(f wx)⁻¹) C)
    (eq : C = band (T.toFinset.image f) a) (size : #C = #T.toFinset) :
    Set.InjOn f T.toFinset ∧
    ¬ Triple (parallelA.image f) (parallelB.image f) (band (T.toFinset.image f) a) := by
  constructor
  · apply card_image_iff.mp
    rw [eq,card_band] at size
    exact size
  have bad := d.bad
  rw [eq] at bad
  simpa only [parallelA,parallelB,image_insert,image_singleton,map_mul,map_one,map_inv] using bad

theorem parallel_small (d : TwoLayers x y (y*x⁻¹) C) (dir : Directions x y) (size : #C = 4)
    (eq : C = ratioPair 1 y a ∪ ratioPair 1 y b) :
    ∃ f : Alphabet →* G, Directions (f wx) (f wy) ∧
      ∀ i, AnyOn (Contact f (fun j => f (parallelTarget j)) termAt tagAt) (fourGoals i) := by
  obtain ⟨f,rfl,rfl,hv,_⟩ := parallel_map x y (b*a⁻¹) 1
  have e : C = band (fourColumns.toFinset.image f) a := by
    rw [eq]
    ext z
    simp only [ratioPair,band,fourColumns,List.toFinset_cons,List.toFinset_nil,
      image_insert,image_empty,map_one,map_mul,map_inv,hv,one_mul,mul_one,mul_assoc,
      inv_mul_cancel,mem_insert,notMem_empty,mem_union,mem_singleton]
    tauto
  obtain ⟨inj,bad⟩ := parallel_image d e (size.trans fourSize.symm)
  exact ⟨f,dir,fourHits d.up dir inj bad⟩

theorem parallel_large (d : TwoLayers x y (y*x⁻¹) C) (dir : Directions x y) (size : #C = 5)
    (eq : C = ratioPair 1 y a ∪ ratioPair 1 y b ∪ {w}) :
    ∃ f : Alphabet →* G, Directions (f wx) (f wy) ∧
      ∀ i, AnyOn (Contact f (fun j => f (parallelTarget j)) termAt tagAt) (flatGoals i) := by
  obtain ⟨f,rfl,rfl,hv,hw⟩ := parallel_map x y (b*a⁻¹) (w*a⁻¹)
  have e : C = band (flatColumns.toFinset.image f) a := by
    rw [eq]
    ext z
    simp only [ratioPair,band,flatColumns,List.toFinset_cons,List.toFinset_nil,
      image_insert,image_empty,map_one,map_mul,map_inv,hv,hw,one_mul,mul_one,mul_assoc,
      inv_mul_cancel,mem_insert,notMem_empty,mem_union,mem_singleton]
    tauto
  obtain ⟨inj,bad⟩ := parallel_image d e (size.trans flatSize.symm)
  exact ⟨f,dir,flatHits d.up dir inj bad⟩

#print axioms parallel_map
#print axioms parallel_image
#print axioms parallel_small
#print axioms parallel_large

end Kourovka.«20.12»
