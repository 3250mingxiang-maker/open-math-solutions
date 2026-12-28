/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import stripcount
public import squareescape

/-!
# Kourovka 20.12. Directions and cyclic columns forced by a square displacement
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

theorem MixedRows.marked (d : MixedRows x y u C) :
    Marking {1,x⁻¹,u,u*y⁻¹} {1,x,y} C 1 u :=
  block_marks d.up d.bad d.full d.size d.last d.grid.xne d.grid.yne (by simp)

theorem MixedRows.no_common (d : MixedRows x y u C)
    (hx : x ∈ powerGroup u) (hy : y ∈ powerGroup u) : False := by
  obtain ⟨i,hi,j,hj,out⟩ := d.marked.translation_gap d.up d.bad d.full d.size d.last
  rw [inv_one,one_mul] at out
  have mem : ∀ b ∈ ({1,x,y} : Finset G), b ∈ powerGroup u := by simp [hx,hy]
  exact out ((powerGroup u).mul_mem ((powerGroup u).inv_mem (mem _ hi)) (mem _ hj))

theorem MixedRows.axis (d : MixedRows x y u C) (e : u = (x⁻¹*y)^2) :
    Beyond (x⁻¹*y) x ∧ Beyond (x⁻¹*y) y := by
  subst u
  let M := powerGroup (x⁻¹*y)
  have a : x⁻¹*y ∈ M := powerGroup_self _
  constructor
  · intro h
    have f : y ∈ M := by simpa using M.mul_mem h a
    exact d.no_common (power_base h 2) (power_base f 2)
  intro h
  have f : x ∈ M := by simpa [← mul_assoc] using M.mul_mem h (M.inv_mem a)
  exact d.no_common (power_base f 2) (power_base h 2)

theorem MixedRows.square_directions (d : MixedRows x y u C) (e : u = (x⁻¹*y)^2) :
    Directions x y := by
  have h : u ∈ middleGroup x y := by
    rw [e]
    exact (middleGroup x y).pow_mem ((middleGroup x y).mul_mem
      ((middleGroup x y).inv_mem (middle_x x y)) (middle_y x y)) 2
  have f := d.beyond d.marked (.inl h) (identity_amenable G)
  exact ⟨f.1,f.2,(d.axis e).2⟩

theorem MixedRows.square_density (d : MixedRows x y u C) (e : u = (x⁻¹*y)^2)
    (hc : c ∈ C) : 3 * #(column (Subgroup.zpowers (x⁻¹*y)) C c) + 2 ≤ 2 * #C := by
  apply (d.axis e).1.strip_bound d.up _ hc
  have a : (x⁻¹*y)*x⁻¹ = u*y⁻¹ := by rw [e,pow_two];group
  rw [stripA,stripB,a,← e,mul_inv_cancel_left]
  exact d.bad

theorem MixedRows.crossed (d : MixedRows x y u C) (e : u = (x⁻¹*y)^2) :
    Multiple {1,x⁻¹,u,u*y⁻¹} {1,x,y} (x⁻¹*y) ∧ x⁻¹*y ≠ 1 ∧ x⁻¹*y ≠ u := by
  have ne : x⁻¹*y ≠ 1 := fun h => (three_distinct d.size rfl).2.2 (inv_mul_eq_one.mp h)
  refine ⟨⟨x⁻¹,by simp,y,by simp,u*y⁻¹,by simp,x,by simp,?_,rfl,?_⟩,ne,?_⟩
  · intro k
    exact disjoint_left.mp d.disjoint (by simp : x⁻¹ ∈ _) (by simp [k])
  · rw [e,pow_two]
    group
  intro k
  exact ne (mul_left_cancel (show x⁻¹*y*(x⁻¹*y) = x⁻¹*y*1 by rw [← pow_two,← e,mul_one,← k]))

#print axioms MixedRows.marked
#print axioms MixedRows.no_common
#print axioms MixedRows.axis
#print axioms MixedRows.square_directions
#print axioms MixedRows.square_density
#print axioms MixedRows.crossed

end Kourovka.«20.12»
