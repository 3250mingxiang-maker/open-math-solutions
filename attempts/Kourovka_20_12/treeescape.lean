/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import treedata
public import suffixtree

/-!
# Kourovka 20.12. Each of the three split trees supplies a unique output
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}

variable {f : Alphabet →* G} {r s : Alphabet}

theorem tree_band (f : Alphabet →* G) (a : G) (r s : Alphabet) :
    insert a (pairEnds 1 (f wy) {a,f r*a} ∪ pairEnds (f wx) (f wy) {a,f s*a}) =
      band ((treeC r s).image f) a := by
  ext z
  simp only [treeC,band,pairEnds,wd,image_insert,image_singleton,map_one,map_inv,map_mul,
    one_mul,mul_one,mul_assoc,mem_insert,mem_union,mem_singleton]
  tauto

theorem tree_bad (d : TwoLayers (f wx) (f wy) (f wy*f wx) C)
    (h : C = insert a (pairEnds 1 (f wy) {a,f r*a} ∪ pairEnds (f wx) (f wy) {a,f s*a})) :
    ¬ Triple (treeA.image f) (alphabetB.image f) (band ((treeC r s).image f) a) := by
  have g := d.bad
  rw [h,tree_band,mul_inv_cancel_right] at g
  simpa only [treeA,alphabetB,image_insert,image_singleton,map_one,map_mul,map_inv] using g

theorem tree_open (d : TwoLayers x y (y*x) C) (dir : Directions x y)
    (e : C = insert a (pairEnds 1 y {a,b} ∪ pairEnds x y {a,c}))
    (l : b = y⁻¹*x*a ∨ b = y⁻¹*x*c) (r : c = y⁻¹*a ∨ c = y⁻¹*b) : False := by
  obtain ⟨f,rfl,rfl,_⟩ := word_model d.up dir
  have model (r s : Alphabet) (br : b = f r*a) (cs : c = f s*a) :
      ¬ Triple (treeA.image f) (alphabetB.image f) (band ((treeC r s).image f) a) :=
    tree_bad d (by rw [← br,← cs];exact e)
  rcases l with h|h <;> rcases r with k|k
  · have bad := model wd wy⁻¹ (by rw [h,wd,map_mul,map_inv]) (by rw [k,map_inv])
    obtain ⟨_,hm,_⟩ := balanced_table.forces d.up dir (map_one f) bad
    exact notMem_empty _ hm
  · have bad := model wd (wy⁻¹*wd) (by rw [h,wd,map_mul,map_inv])
      (by simp only [k,h,wd,map_mul,map_inv,mul_assoc])
    obtain ⟨p,hp,g⟩ := longRight_table.forces d.up dir (map_one f) bad
    rw [mem_singleton] at hp
    rw [hp] at g
    have eq : f (wy*wy*wx⁻¹*wy*wy*wx⁻¹*wy*wx) = 1 := by
      rw [show wy*wy*wx⁻¹*wy*wy*wx⁻¹*wy*wx =
        wy*wy*(wx⁻¹*wy⁻¹*wx*wy⁻¹*wy⁻¹*wx)⁻¹ by decide +kernel,map_mul,map_inv,g,mul_inv_cancel]
    obtain ⟨_,hm,_⟩ := longRightAgain_table.forces d.up dir eq bad
    exact notMem_empty _ hm
  · have bad := model (wd*wy⁻¹) wy⁻¹ (by simp only [h,k,wd,map_mul,map_inv,mul_assoc])
      (by rw [k,map_inv])
    obtain ⟨_,hm,_⟩ := longLeft_table.forces d.up dir (map_one f) bad
    exact notMem_empty _ hm
  apply dir.two.minus (show 0 < (2:ℕ) by decide) 1
  rw [pow_one,mul_inv_eq_one,pow_two]
  apply mul_right_cancel (b := c)
  calc
    f wy * f wy * c = f wy * b := by rw [k];group
    _ = f wx*c := by rw [h];group

#print axioms tree_band
#print axioms tree_bad
#print axioms tree_open

end Kourovka.«20.12»
