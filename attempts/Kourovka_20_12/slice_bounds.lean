/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import sixslice

/-!
# Kourovka 20.12. Coset estimates for translated six-element sets
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem TwoLayers.six_gap (d : TwoLayers x y u C)
    (few : #(sites (Subgroup.zpowers u) (sixGrid x y)) ≤ 3) :
    Beyond u x := by
  classical
  intro hx
  let U := Subgroup.zpowers u
  have hy : y ∉ powerGroup u := d.translation_gap hx
  have sub : ∀ i ∈ ({1,x} : Finset G), i ∈ powerGroup u := by simp [hx]
  have sep : ApartColumns U {1,x} (band {1,x⁻¹} y) := by
    intro i hi j hj h
    have k := (powerGroup u).mul_mem (cyclic_axis h) (sub _ hi)
    rw [inv_mul_cancel_right] at k
    exact off_band (R := {1,x⁻¹}) (by simp [hx]) hy _ hj k
  have l := two_site_lower (D := sixGrid x y) sep
    (by simp [sixGrid,insert_subset_iff,singleton_subset_iff])
    (by simp [band,sixGrid,insert_subset_iff,singleton_subset_iff])
  have a : position U 1 ≠ position U x := fun e =>
    d.axis_gap.1 (by simpa using position_eq.mp e.symm)
  have b : position U 1 ≠ position U x⁻¹ := fun e =>
    d.axis_gap.2 (by simpa using position_eq.mp e.symm)
  have one : #(sites U {1,x}) = 2 := by simp [sites,a]
  have two : #(sites U {1,x⁻¹}) = 2 := by simp [sites,b]
  rw [sites_band,one,two] at l
  exact (by decide : ¬ 2+2 ≤ (3:ℕ)) (l.trans few)

theorem TwoLayers.six_bounds (d : TwoLayers x y u C) (hy : Beyond x y) (a : G) :
    SliceBounds u x a (band (sixGrid x y) a) := by
  refine ⟨mem_band.mpr ⟨1,by simp [sixGrid],one_mul _⟩,?_,?_,?_,?_⟩
  · rw [card_band,(d.six_size hy).1]
  · rw [sites_band];exact six_rows _ _
  · rw [sites_band];exact d.six_lower
  rw [sites_band];exact d.six_gap

omit [DecidableEq G] in
theorem SliceBounds.invert (p : SliceBounds u x⁻¹ a P) : SliceBounds u x a P := by
  refine ⟨p.mem,p.size,?_,p.layers,fun e => by simpa only [inv_inv] using (p.off e).flip⟩
  simpa only [Subgroup.zpowers_inv] using p.rows

#print axioms TwoLayers.six_gap
#print axioms TwoLayers.six_bounds
#print axioms SliceBounds.invert

end Kourovka.«20.12»
