/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import aligned_axis

/-!
# Kourovka 20.12. Bound the growth of a product by simultaneous returns on its two factors
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

/-- A partial row of the multiplication table that can be deleted in
every column with a forward step, preserving all product labels. -/
structure RightSegment (K T : Finset G) (v : G) : Prop where
  ne : v ≠ 1
  start : K ⊆ T
  step : band K v ⊆ T

theorem RightSegment.inter (d : RightSegment K T v) :
    #K ≤ #(T ∩ band T v) := by
  rw [← card_band K v]
  exact card_le_card (subset_inter d.step (image_subset_image d.start))

theorem RightSegment.sites (d : RightSegment K T v) (h2 : HasUniqueNProd 2 G)
    {J : Subgroup G} (hv : v ∈ J) :
    #K + #(Kourovka.«20.12».sites J T⁻¹) ≤ #T := by
  have sub : K⁻¹ ⊆ returns v⁻¹ T⁻¹ := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_inv.mp ha
    exact mem_returns.mpr ⟨inv_mem_inv (d.start ht),by
      rw [← mul_inv_rev]; exact inv_mem_inv (d.step (mem_image_of_mem _ ht))⟩
  have k := card_le_card sub
  have a := sites_return_bound h2 (inv_ne_one.mpr d.ne) (J.inv_mem hv) T⁻¹
  have b := returns_le v⁻¹ T⁻¹
  rw [card_inv] at k a b
  omega

theorem RightSegment.product (d : RightSegment K T v) (h2 : HasUniqueNProd 2 G) (V : Finset G) :
    #(T*V) + #K * #(returns v V) ≤ #T * #V := by
  let S := T ×ˢ V
  let D := band K v ×ˢ returns v V
  have inc : D ⊆ S := by
    intro p hp
    obtain ⟨l,r⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨d.step l,(mem_returns.mp r).1⟩
  let f := fun t : G × G => t.1*t.2
  have cover : T*V ⊆ (S \ D).image f := by
    intro t ht
    let Y := V.filter fun y => t*y⁻¹ ∈ T
    have ne : Y.Nonempty := by
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp ht
      exact ⟨q,mem_filter.mpr ⟨hq,by rwa [mul_inv_cancel_right]⟩⟩
    obtain ⟨b,hb,out⟩ := left_exit h2 (inv_ne_one.mpr d.ne) ne
    rw [inv_inv] at out
    obtain ⟨l,r⟩ := mem_filter.mp hb
    refine mem_image.mpr ⟨(t*b⁻¹,b),mem_sdiff.mpr ⟨mem_product.mpr ⟨r,l⟩,?_⟩,inv_mul_cancel_right _ _⟩
    intro h
    obtain ⟨a,k⟩ := mem_product.mp h
    obtain ⟨z,hz,e⟩ := mem_band.mp a
    change z*v = t*b⁻¹ at e
    exact out (mem_filter.mpr ⟨(mem_returns.mp k).2,by
      rw [mul_inv_rev,← mul_assoc,← e,mul_inv_cancel_right];exact d.start hz⟩)
  have g := (card_le_card cover).trans card_image_le
  have n := card_le_card inc
  rw [card_sdiff_of_subset inc] at g
  unfold S D at g n
  rw [card_product,card_product,card_band] at g n
  omega

theorem RightSegment.cost (d : RightSegment K T v) (h2 : HasUniqueNProd 2 G)
    (base : #T ≤ m) (gap : #T ≤ #K + n) (V : Finset G) :
    #(T*V) ≤ n * #(returns v V) + m * (#V - #(returns v V)) := by
  have a := d.product h2 V
  have b := Nat.mul_le_mul_right #(returns v V) gap
  rw [add_mul] at b
  have c := Nat.mul_le_mul_right (#V - #(returns v V)) base
  have e : #T * (#V - #(returns v V)) + #T * #(returns v V) = #T * #V := by
    rw [← mul_add,Nat.sub_add_cancel (returns_le v V)]
  omega

#print axioms RightSegment.inter
#print axioms RightSegment.sites
#print axioms RightSegment.product
#print axioms RightSegment.cost

end Kourovka.«20.12»
