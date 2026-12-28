/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import pair_pattern

/-!
# Kourovka 20.12. Symmetries of the twelve-suffix configuration
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

structure Twelve (x y u : G) (C : Finset G) : Prop where
  mixed : MixedRows x y u C
  dir : Directions x y
  size : #C = 5
  total : #(({1,x,y} : Finset G)*C) = 12
  pair : ∃ a b, PairPattern x y a b C

theorem twelve_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    Twelve x y u {1,y⁻¹*x,v,y⁻¹*x*v,w} :=
  ⟨(aligned_85 h2 g).mixed,directions_85 h2 g,g.cols,suffix_twelve_85 h2 g,
    1,v,(aligned_85 h2 g).pattern⟩

theorem Twelve.privateBlock (h : Twelve x y u C) :
    PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹} := by
  obtain ⟨_,_,pat⟩ := h.pair
  exact h.mixed.five_private h.mixed.marked h.size.le (pat.paired h.size)

theorem Twelve.three (h : Twelve x y u C) :
    #(doubleEnds x y C) + #(otherEnds x y C) = 3 := by
  have k := suffix_account x y C
  rw [h.total,h.size] at k
  omega

theorem PairPattern.exchange (h : PairPattern x y a b C) : PairPattern x y b a C := by
  have e : ({b,a} : Finset G) = {a,b} := by ext; simp [or_comm]
  exact ⟨h.ne.symm,by rw [e]; exact h.starts,by rw [e]; exact h.ends,
    by rw [e]; exact h.apart,by rw [e]; exact h.off⟩

theorem PairPattern.flip (h : PairPattern x y a b C) :
    PairPattern y x (y⁻¹*x*a) (y⁻¹*x*b) C := by
  have e : ({y⁻¹*x*a,y⁻¹*x*b} : Finset G) = ({a,b} : Finset G).image (y⁻¹*x*·) := by
    rw [image_insert,image_singleton]
  have undo (s : G) : x⁻¹*y*(y⁻¹*x*s) = s := by group
  refine ⟨fun k => h.ne (mul_left_cancel k),?_,?_,?_,?_⟩
  · rw [e]
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact h.ends s hs
  · rw [e]
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    rw [undo];exact h.starts s hs
  · rw [e]
    intro i hi j hj
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    rw [undo];exact (h.apart t ht s hs).symm
  rw [e]
  intro i hi
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  rw [show y*(y⁻¹*x*s) = x*s by group]
  exact h.off s hs

theorem Twelve.flip (h : Twelve x y u C) : Twelve y x u⁻¹ C := by
  obtain ⟨_,_,pat⟩ := h.pair
  have e : ({1,y,x} : Finset G) = {1,x,y} := by ext; simp [or_comm]
  exact ⟨h.mixed.swap,h.dir.swap,h.size,by rw [e,h.total],_,_,pat.flip⟩

theorem PairPattern.shift (h : PairPattern x y a b C) (v : G) :
    PairPattern x y (a*v) (b*v) (band C v) := by
  have e : ({a*v,b*v} : Finset G) = ({a,b} : Finset G).image (·*v) := by
    rw [image_insert,image_singleton]
  refine ⟨fun k => h.ne (mul_right_cancel k),?_,?_,?_,?_⟩
  · rw [e]
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact mem_band.mpr ⟨_,h.starts s hs,rfl⟩
  · rw [e]
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact mem_band.mpr ⟨_,h.ends s hs,mul_assoc _ _ _⟩
  · rw [e]
    intro i hi j hj k
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    rw [← mul_assoc] at k
    exact h.apart s hs t ht (mul_right_cancel k)
  rw [e]
  intro i hi k
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  obtain ⟨c,hc,l⟩ := mem_band.mp k
  rw [← mul_assoc] at l
  exact h.off s hs ((mul_right_cancel l) ▸ hc)

theorem Twelve.shift (h : Twelve x y u C) (v : G) : Twelve x y u (band C v) := by
  obtain ⟨_,_,pat⟩ := h.pair
  have e : C * ({v} : Finset G) = band C v := by
    ext i
    simp [mem_mul,mem_band]
  have bad := bad_right_pad h.mixed.bad {v}
  rw [e] at bad
  have size := (card_band C v).trans h.size
  exact ⟨⟨h.mixed.up,bad,h.mixed.size,card_pos.mp (by omega)⟩,h.dir,size,
    by rw [mul_band,card_band,h.total],_,_,pat.shift v⟩

#print axioms twelve_85
#print axioms Twelve.privateBlock
#print axioms Twelve.three
#print axioms PairPattern.exchange
#print axioms PairPattern.flip
#print axioms Twelve.flip
#print axioms PairPattern.shift
#print axioms Twelve.shift

end Kourovka.«20.12»
