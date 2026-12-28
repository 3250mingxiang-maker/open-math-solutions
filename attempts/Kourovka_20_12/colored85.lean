/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module
public import contact_shift
public import contact_colors

/-!
# Kourovka 20.12. Tight mixed contacts have a balanced two-coloring
-/

@[expose] public section
namespace Kourovka.«20.12»
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]
variable {g x y u t z a b c d i j p q w v : G}
variable {A B C D P Q S U V : Finset G} {m n k : ℕ}
variable {L R K T E : Finset G} {l r s : G}

theorem MixedRows.sides_big (d : MixedRows x y u C) :
    2 ≤ #({1,x⁻¹} : Finset G) ∧ 2 ≤ #({u,u*y⁻¹} : Finset G) := by
  have n : u ≠ u*y⁻¹ := fun e => inv_ne_one.mpr d.grid.yne
    (mul_left_cancel (e.symm.trans (mul_one _).symm))
  exact ⟨one_lt_card.mpr ⟨1,by simp,x⁻¹,by simp,(inv_ne_one.mpr d.grid.xne).symm⟩,
    one_lt_card.mpr ⟨u,by simp,u*y⁻¹,by simp,n⟩⟩

theorem MixedRows.step_edge (d : MixedRows x y u C)
    (h : g ∈ ({x,y} : Finset G)) (a : G) : SideEdge {1,x⁻¹} {u,u*y⁻¹} a (g*a) := by
  rcases mem_insert.mp h with e|e
  · rw [e]
    exact ⟨fun k => d.grid.xne (mul_right_cancel (k.symm.trans (one_mul _).symm)),
      1,x⁻¹,.inl ⟨by simp,by simp⟩,by group⟩
  rw [mem_singleton.mp e]
  exact ⟨fun k => d.grid.yne (mul_right_cancel (k.symm.trans (one_mul _).symm)),
    u,u*y⁻¹,.inr ⟨by simp,by simp⟩,by group⟩

theorem MixedRows.color_steps (d : MixedRows x y u C)
    (pr : PrivateBlock {1,x⁻¹,u,u*y⁻¹} {1,x⁻¹} {u,u*y⁻¹})
    {f g : G → ℕ} (c : ContactPartition {1,x⁻¹} {u,u*y⁻¹} T D 2 f g)
    (ha : a ∈ T) (hb : b ∈ ({x,y} : Finset G)) (ht : b*a ∈ T) :
    f a + f (b*a) = 1 := by
  obtain ⟨l,r⟩ := d.sides_big
  have k := c.proper pr (MixedRows.parts x y u) d.disjoint l r ha ht (d.step_edge hb a)
  have n := c.onInput _ ha
  have m := c.onInput _ ht
  omega

theorem color_85 (h2 : HasUniqueNProd 2 G) (g : MarkedWords x y y x x u v w)
    (nine : #(mixedContacts x y u {1,y⁻¹*x,v,y⁻¹*x*v,w}) = 9) :
    let C := ({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G);
    let T := mixedInputs x y u C;
    let I := mixedContacts x y u C;
    #T = 11 ∧ #(suffixProducts x y u C) = 4 ∧
    ∃ f h, ContactPartition {1,x⁻¹} {u,u*y⁻¹} T I 2 f h ∧
      (∀ a ∈ T, ∀ b ∈ ({x,y} : Finset G), b*a ∈ T → f a + f (b*a) = 1) ∧
      (∀ i < 2, #(({1,x⁻¹,u,u*y⁻¹} : Finset G) * (T.filter fun a => f a = i)) =
        3 * #(T.filter fun a => f a = i) + 1) := by
  let C := ({1,y⁻¹*x,v,y⁻¹*x*v,w} : Finset G)
  have d := (aligned_85 h2 g).mixed
  have pr := d.five_private g.left g.cols.le (paired_85 _ _ _ _)
  have b := d.two_spare pr
  have e := d.input_cost
  have n := d.suffix_lower
  rw [g.cols] at e n
  have k : #(mixedInputs x y u C) = 11 := by unfold C;omega
  obtain ⟨f,h,c⟩ := d.inputs.partition pr (MixedRows.parts x y u) d.disjoint
  rw [k,nine] at c
  refine ⟨k,by omega,f,h,c,fun _ ha _ hb ht => d.color_steps pr c ha hb ht,?_⟩
  intro i hi
  have t := c.tight i hi
  have a := t.full
  have r := (t.volume pr (MixedRows.parts x y u) d.disjoint d.sides_big.1 d.sides_big.2).2.2.2
  rw [d.full] at r
  omega

#print axioms MixedRows.sides_big
#print axioms MixedRows.step_edge
#print axioms MixedRows.color_steps
#print axioms color_85

end Kourovka.«20.12»
