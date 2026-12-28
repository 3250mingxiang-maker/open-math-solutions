/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import block_pins

/-!
# Kourovka 20.12. The required overlap of the two six-element sets
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem TwoBlocks.slice (d : TwoBlocks x y u C P Q a b) (pa : P = {a,y⁻¹*a})
    (w : L*B = fiveGrid x y) (one : ∀ g, Multiple L B g → g = 1) :
    SliceData u a L B C P (band (sixGrid x y) a) := by
  have col : P = band {1,y⁻¹} a := by simp [pa,band]
  have table : L*B*P = band (pairGrid x y) a := by rw [col,mul_band,w,grid_pair_eq]
  have cnt := d.layers.six_size d.beyond
  refine ⟨by rw [d.eq];exact subset_union_left,?_,?_,?_⟩
  · rw [table,pair_six]
    exact image_subset_image subset_union_left
  · intro t ht ne
    obtain ⟨r,hr,rfl⟩ := mem_band.mp ht
    rw [col]
    apply SingleAt.band
    apply d.layers.pair_single d.beyond w one
    · rw [w,grid_pair_eq,pair_six];exact mem_union_left _ hr
    intro m
    rcases mem_insert.mp m with e|e
    · exact ne (by rw [e,one_mul])
    exact disjoint_left.mp cnt.2 hr e
  intro t ht off
  rw [table,pair_six] at ht
  obtain ⟨r,hr,rfl⟩ := mem_band.mp ht
  have right := (mem_union.mp hr).resolve_left (fun e => off (mem_band.mpr ⟨r,e,rfl⟩))
  have pin : Pinned u {1,x⁻¹} {1,x,y} C P (r*a) := by
    rcases mem_insert.mp right with h|h
    · rw [h];exact d.pin_suffix pa
    rw [mem_singleton.mp h];exact d.pin_prefix pa
  unfold Pinned at pin ⊢
  rw [w]
  rwa [five_grid] at pin

theorem TwoBlocks.both_slices (d : TwoBlocks x y u C P Q a b) :
    ∃ D, SliceBounds u x a D ∧ SliceData u a {1,x⁻¹} {1,x,y} C P D ∧
      (D = band (sixGrid x y) a ∧ P = {a,y⁻¹*a} ∨
       D = band (sixGrid x⁻¹ (x⁻¹*y)) a ∧ P = {a,y⁻¹*x*a}) := by
  rcases d.left with e|e
  · exact ⟨_,d.layers.six_bounds d.beyond a,d.slice e (five_grid _ _) d.layers.only,.inl ⟨rfl,e⟩⟩
  have p : P = {a,(x⁻¹*y)⁻¹*a} := by rw [e,mul_inv_rev,inv_inv]
  exact ⟨_,(d.flip.layers.six_bounds d.flip.beyond a).invert,
    d.flip.slice p ((five_grid x y).trans (grid_flip _ _)) d.layers.only,.inr ⟨rfl,e⟩⟩

theorem TwoBlocks.three_contacts (d : TwoBlocks x y u C P Q a b) (pa : P = {a,y⁻¹*a}) :
    (Q = {b,y⁻¹*b} ∧ 3 ≤ #(band (sixGrid x y) a ∩ band (sixGrid x y) b)) ∨
    (Q = {b,y⁻¹*x*b} ∧ 3 ≤ #(band (sixGrid x y) a ∩ band (sixGrid x⁻¹ (x⁻¹*y)) b)) := by
  obtain ⟨D,k,m,h⟩ := d.swap.both_slices
  have bound := d.layers.six_bounds d.beyond a
  have dat := d.slice pa (five_grid _ _) d.layers.only
  have lower := bound.overlap k d.layers.up d.layers.une (fun _ =>
    dat.neighbors m d.eq d.apart d.layers.split d.layers.une)
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩
  · exact .inl ⟨e,lower⟩
  exact .inr ⟨e,lower⟩

#print axioms TwoBlocks.slice
#print axioms TwoBlocks.both_slices
#print axioms TwoBlocks.three_contacts

end Kourovka.«20.12»
