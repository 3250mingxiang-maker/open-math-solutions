/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import grid_exact

/-!
# Kourovka 20.12. Separated translates and alternating paths through the two marks
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem TwoLayers.product_set (x y u : G) :
    ({1,x⁻¹,u,u*x⁻¹} : Finset G) * {1,x,y} = {1,u} * fiveGrid x y := by
  rw [← four_ordered,mul_assoc,five_grid]

theorem TwoLayers.grid_inj (d : TwoLayers x y u C) (size : #C ≤ 5)
    (hi : i ∈ ({1,u} : Finset G)) (hj : j ∈ ({1,u} : Finset G))
    (ha : a ∈ fiveGrid x y) (hb : b ∈ fiveGrid x y) (e : i*a = j*b) :
    i = j ∧ a = b := by
  have c := (d.marked.ten d.up d.bad d.full d.size d.last size).1
  rw [TwoLayers.product_set] at c
  have f : #(({1,u} : Finset G)*fiveGrid x y) = #({1,u} : Finset G) * #(fiveGrid x y) := by
    rw [c,d.five_count,card_pair d.une.symm]
  have g : (i,a) = (j,b) := card_mul_iff.mp f (show (i,a) ∈ _ from ⟨hi,ha⟩)
    (show (j,b) ∈ _ from ⟨hj,hb⟩) e
  exact Prod.mk.inj g

theorem TwoLayers.grid_ne (d : TwoLayers x y u C) (size : #C ≤ 5)
    (ha : a ∈ fiveGrid x y) (hb : b ∈ fiveGrid x y) : a ≠ u*b := by
  intro e
  exact d.une (d.grid_inj size (by simp : u ∈ _) (by simp : (1:G) ∈ _) hb ha
    (by rw [← e,one_mul])).1

theorem TwoLayers.off_marks (d : TwoLayers x y u C) (size : #C ≤ 5)
    (hi : i ∈ ({1,u} : Finset G)) (ha : a ∈ fourOuter x y) :
    i*a ∈ (({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}) \ {1,u} := by
  rw [TwoLayers.product_set]
  have h := four_sub x y ha
  apply mem_sdiff.mpr
  refine ⟨mul_mem_mul hi h,fun g => ?_⟩
  exact d.outer_ne ha (d.grid_inj size hi g h (by simp [fiveGrid] : (1:G) ∈ _)
    (by rw [mul_one])).2

theorem TwoLayers.free_end (d : TwoLayers x y u C) (size : #C ≤ 5)
    (path : Ends (({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}) {1,u} S a b)
    (hb : b ∈ S*{1,u}) (hc : c ∈ fiveGrid x y) : b*c ≠ a := by
  have only := (d.marked.ten d.up d.bad d.full d.size d.last size).2
  obtain ⟨ne,out,_⟩ := path.force only d.up d.bad (by simp) d.last
  change c ∈ insert 1 (fourOuter x y) at hc
  rcases mem_insert.mp hc with rfl|off
  · simpa using ne.symm
  intro e
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hb
  rw [← e,mul_assoc] at out
  exact out (mul_mem_mul hp (d.off_marks size hq off))

/-- Neither orientation of a grid element can close an alternating path. -/
theorem TwoLayers.avoid_end (d : TwoLayers x y u C) (size : #C ≤ 5)
    (path : AltPath u x a b) (hc : c ∈ fiveGrid x y) : b*c ≠ a ∧ a*c ≠ b := by
  let P := ({1,x⁻¹,u,u*x⁻¹} : Finset G)*{1,x,y}
  have main : 1 ∈ P := by simp [P,mem_mul]
  have next : u ∈ P := by
    simpa only [mul_one] using mul_mem_mul
      (show u ∈ ({1,x⁻¹,u,u*x⁻¹} : Finset G) by simp)
      (show (1:G) ∈ ({1,x,y} : Finset G) by simp)
  have flank (t : G) (ht : t ∈ ({1,u} : Finset G)) :
      t*x ∈ P \ {1,u} ∧ t*x⁻¹ ∈ P \ {1,u} :=
    ⟨d.off_marks size ht (by simp [fourOuter]),d.off_marks size ht (by simp [fourOuter])⟩
  obtain ⟨_,ends,l,r⟩ := path.ends main next flank
  exact ⟨d.free_end size ends r hc,d.free_end size ends.swap l hc⟩

#print axioms TwoLayers.product_set
#print axioms TwoLayers.grid_inj
#print axioms TwoLayers.grid_ne
#print axioms TwoLayers.off_marks
#print axioms TwoLayers.free_end
#print axioms TwoLayers.avoid_end

end Kourovka.«20.12»
