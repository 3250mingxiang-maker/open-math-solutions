/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import triangle_terms
public import triangle_steps

/-!
# Kourovka 20.12. Five horizontal contacts at most, without a badness assumption
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

variable {f : Alphabet →* G}

attribute [local irreducible] segment

omit [DecidableEq G] in
theorem triangle_forbids (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy)) :
    ForbidRange (Contact f (triTarget v w) triWord triTag) triDB 0 3265 := by
  have a : ForbidRange (Contact f (triTarget v w) triWord triTag) triDB 0 1067 :=
    termTest_segment (source := triDiffCode) h2 d differenceProofs
  have b : ForbidRange (Contact f (triTarget v w) triWord triTag) triDB 1067 2198 :=
    triTest_segment (source := triTestCode) h2 d triangleProofs
  exact a.chain b

theorem five_horizontal (h2 : HasUniqueNProd 2 G) (d : Directions (f wx) (f wy)) (v w : G) :
    hits f v qqList.val + hits f w qsList.val + hits f (w*v⁻¹) qsList.val ≤ 5 := by
  by_contra! high
  have a := triChoices_sound h2 d high
  have b := optionLines (D := triChoices) (src := triRefCode) (n := 304)
    (triangle_forbids h2 d) triangleResolve a
  exact ForbidRange.done (n := 3568) b triangleEmpty

theorem Directions.thirteen_large (d : Directions x y) (h2 : HasUniqueNProd 2 G)
    (high : 13 ≤ #((({1,x,y} : Finset G) * {1,y⁻¹*x,v,y⁻¹*x*v,w}))) :
    10 ≤ #(singles {1,x⁻¹} {1,x,y} {1,y⁻¹*x,v,y⁻¹*x*v,w}) ∨
    10 ≤ #(singles {1,y⁻¹} {1,x,y} {1,y⁻¹*x,v,y⁻¹*x*v,w}) := by
  obtain ⟨f,rfl,rfl,h⟩ := word_model h2 d
  by_contra! small
  have a := six_contacts h high (Nat.le_of_lt_succ small.1) (Nat.le_of_lt_succ small.2)
  have b := five_horizontal h2 d v w
  omega

theorem MixedRows.nine_each (d : MixedRows x y u C) (size : #C = 5)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹}) :
    #(singles {1,x⁻¹} {1,x,y} C) ≤ 9 ∧ #(singles {1,y⁻¹} {1,x,y} C) ≤ 9 := by
  have l : singles {1,x⁻¹} {1,x,y} C ⊆ mixedContacts x y u C :=
    fun _ k => (mem_singles.mp k).both d.bad (MixedRows.parts x y u)
  have el := card_le_card l
  have er := card_le_card d.single_target
  rw [card_image_of_injective _ (fun _ _ => mul_left_cancel)] at er
  have n := (d.nine size pr).1
  omega

theorem suffix_twelve_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w) :
    #((({1,x,y} : Finset G) * {1,y⁻¹*x,v,y⁻¹*x*v,w})) = 12 := by
  have d := (aligned_85 h2 g).mixed
  have n := d.suffix_size g.cols g.left g.right
  have k := d.nine_each g.cols (d.five_private g.left g.cols.le (paired_85 _ _ _ _))
  by_contra ne
  have q := (directions_85 h2 g).thirteen_large h2 (v := v) (w := w) (by omega)
  omega

#print axioms triangle_forbids
#print axioms five_horizontal
#print axioms Directions.thirteen_large
#print axioms MixedRows.nine_each
#print axioms suffix_twelve_85

end Kourovka.«20.12»
